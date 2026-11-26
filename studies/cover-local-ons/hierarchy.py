"""Numerical replay of the local VB compression hierarchy.

Each job is computed synchronously at its birth prefix and first becomes
visible one block later. This reproduces the information and publication
schedule, not the paper's deamortized per-round operation budget.
The peeling and optimization use binary64; the moment reduction is exact
rational arithmetic for the represented numerical anchor. Optional overrides
of the degree, score threshold or solver tolerance are experimental.
"""

from dataclasses import dataclass
from fractions import Fraction
from itertools import chain
from math import ceil, isfinite, ldexp, log, log2

import numpy as np

from moment_sketch import _moment_relation
from pair_vb import _quasi_newton


@dataclass(frozen=True)
class Snapshot:
    timestamp: int
    parent_timestamp: int
    high: tuple           # indices in the immutable raw history
    representatives: tuple  # tuples (normalized original row, positive mass)
    anchor_report: object

    @property
    def mass(self):
        return len(self.high) + sum(mass for _, mass in self.representatives)


class _WeightedView:
    def __init__(self, d, floor, history, indices, representatives):
        self.dimension = d
        self.floor = floor
        self.history = history
        self.indices = indices
        self.representatives = representatives
        self.retained_rows = len(indices) + len(representatives)

    def weighted_rows(self):
        return chain(self.representatives, ((self.history[i], 1) for i in self.indices))


def _peel(raw, anchor, threshold):
    """Return disjoint high and low positions in the source's raw-row list."""
    if not raw:
        return [], []
    rows = np.array(raw, dtype=float)
    g = rows / (rows @ anchor)[:, None]
    surviving = np.arange(len(rows))
    high = []
    while len(surviving):
        current = g[surviving]
        gram = np.eye(len(anchor)) + current.T @ current
        whitened = np.linalg.solve(np.linalg.cholesky(gram), current.T)
        scores = np.sum(whitened**2, axis=0)
        marked = scores > threshold / 2
        high.extend(surviving[marked].tolist())
        surviving = surviving[~marked]
        if sum(scores[marked]) < .5:
            break
    return high, surviving.tolist()


def _reduce(raw, anchor, degree):
    """Preserve moments of r / <r,anchor> while retaining original rows."""
    rational_anchor = tuple(Fraction(float(value)) for value in anchor)
    weights = {}
    originals = {}
    for row in raw:
        gain = sum(x * y for x, y in zip(row, rational_anchor))
        scaled = tuple(x / gain for x in row)
        if scaled in weights:
            weights[scaled] += 1
            continue
        weights[scaled] = Fraction(1)
        originals[scaled] = row
        points = list(weights)
        relation = _moment_relation(points, degree)
        if relation is None:
            continue
        step = min(weights[p] / h for p, h in zip(points, relation) if h > 0)
        for p, h in zip(points, relation):
            weights[p] -= step * h
            if weights[p] == 0:
                del weights[p]
                del originals[p]
    return tuple((originals[p], mass) for p, mass in weights.items())


class HierarchyPortfolio:
    """Compute a portfolio before each update; retain raw rows for job replay.

    The defaults choose the paper's degree, score threshold, and requested
    objective tolerance. Binary64 optimization may miss this last tolerance:
    inspect diagnostics.target_met and snapshot.anchor_report.target_met.
    """

    def __init__(self, d, horizon, levels=2, gamma=.2, *, moment_degree=None,
                 peel_threshold=None, solve_target=None):
        if any(type(x) is not int or x < 1 for x in (d, horizon, levels)):
            raise ValueError("dimension, horizon and levels must be positive integers")
        if not 0 < gamma < .5:
            raise ValueError("gamma must be between zero and one half")
        if moment_degree is not None and (type(moment_degree) is not int or moment_degree < 2):
            raise ValueError("moment degree must be an integer at least two")
        if peel_threshold is not None and not 0 < peel_threshold <= 1:
            raise ValueError("peeling threshold must be in (0,1]")
        if solve_target is not None and (not isfinite(solve_target) or solve_target <= 0):
            raise ValueError("solver target must be positive and finite")
        self.d, self.horizon = d, horizon
        self.floor = 8 / (horizon + 23*d - 7)
        size = 64 * (horizon + d + levels + 1)
        self.rho = ldexp(1.0, -2 - ceil(gamma * log2(size)))
        self.degree = ceil(40 / gamma) + 2 if moment_degree is None else moment_degree
        self.threshold_override = peel_threshold
        self.solve_target = 8 * size**(-12) if solve_target is None else solve_target
        # Correct the root near exact integer powers without rounding a block down.
        radix = max(2, int(horizon ** (1 / (levels + 1))))
        while radix ** (levels + 1) < horizon:
            radix += 1
        while radix > 2 and (radix-1) ** (levels + 1) >= horizon:
            radix -= 1
        self.block_lengths = tuple(radix**j for j in range(levels, 0, -1))
        self.snapshots = [{} for _ in self.block_lengths]
        self.history = []
        self.log_wealth = 0.
        self.diagnostics = None
        self._weights = np.full(d, 1. / d)
        self._uniform_only = d == 1 or d > horizon
        if not self._uniform_only:
            self._predict_from_prefix(0)

    def _source(self, level, t):
        if level >= 0:
            block = self.block_lengths[level]
            stamp = (t // block - 1) * block
            if stamp > 0:
                frozen = self.snapshots[level][stamp]
                indices = frozen.high + tuple(range(stamp, t))
                return stamp, indices, frozen.representatives
        return 0, tuple(range(t)), ()

    def _solve(self, indices, reps):
        view = _WeightedView(self.d, self.floor, self.history, indices, reps)
        return _quasi_newton(view, self._weights, self.solve_target, None)

    def _build(self, level, stamp):
        parent, indices, protected = self._source(level - 1, stamp)
        anchor, report = self._solve(indices, protected)
        raw = [self.history[i] for i in indices]
        budget = 4*self.block_lengths[level] + 14*(self.d - 1) + 1
        tau = self.rho**2 / (32 * (budget + 1))
        if self.threshold_override is not None:
            tau = self.threshold_override
        high, low = _peel(raw, anchor, tau)
        added = _reduce((raw[j] for j in low), anchor, self.degree)
        # Previously sealed atoms are never reclassified or reduced.
        self.snapshots[level][stamp] = Snapshot(
            stamp, parent, tuple(indices[j] for j in high), protected + added, report)

    def _predict_from_prefix(self, t):
        _, indices, reps = self._source(len(self.block_lengths) - 1, t)
        self._weights, self.diagnostics = self._solve(indices, reps)

    def predict(self):
        return tuple(float(x) for x in self._weights)

    def update(self, row):
        """Ingest the observed returns and return the preceding portfolio's log gain."""
        if len(self.history) >= self.horizon:
            raise ValueError("horizon exhausted")
        values = tuple(Fraction(x.item() if isinstance(x, np.generic) else x) for x in row)
        if len(values) != self.d or min(values) < 0 or max(values) == 0:
            raise ValueError("expected a nonzero nonnegative vector of the stated dimension")
        peak = max(values)
        normalized = tuple(x / peak for x in values)
        gain = log(float(np.dot(self._weights, np.array(normalized, dtype=float))))
        gain += log(peak.numerator) - log(peak.denominator)
        self.log_wealth += gain
        self.history.append(normalized)
        t = len(self.history)
        if self._uniform_only or t == self.horizon:
            return gain
        for level, block in enumerate(self.block_lengths):
            if t % block == 0 and t + block < self.horizon:
                self._build(level, t)
        self._predict_from_prefix(t)
        return gain

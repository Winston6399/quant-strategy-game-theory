"""Dyadic local ONS for markets with few small return factors per row.

Chart enumeration uses rational feasibility witnesses. Online optimization and
mixing use NumPy binary64 arithmetic. The complexity proof counts real
arithmetic operations. A projection report describes its numerical stopping
condition, which need not certify an exact-arithmetic error bound.
"""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import ceil, isfinite, log, sqrt

import numpy as np


def _witness(d, heads, levels, beta, h):
    """Find a simplex point in the closed inner chart, or prove infeasibility."""
    n = d - len(heads)
    tau = max(beta, n*h, 1 - 2*sum(levels))
    if tau > 2*beta:
        return None
    lower = [max(h, x, tau/n) for x in levels]
    upper = [2*x for x in levels]
    spare = 1 - tau - sum(lower)
    if spare < 0 or any(lo > hi for lo, hi in zip(lower, upper)):
        return None
    point = [tau/n] * d
    for i, lo, hi in zip(heads, lower, upper):
        extra = min(hi-lo, spare)
        point[i] = lo + extra
        spare -= extra
    return tuple(point) if spare == 0 else None


def _charts(d, horizon, k):
    h = Fraction(1, horizon+d)
    bins = [Fraction(1, 1 << j)
            for j in range(1, (horizon+d-1).bit_length()+1)]
    for heads in combinations(range(d), k):
        tails = tuple(i for i in range(d) if i not in heads)
        for levels in product(bins, repeat=k):
            for beta in bins:
                witness = _witness(d, heads, levels, beta, h)
                if witness is not None:
                    yield heads, tails, levels, beta, witness


@dataclass(frozen=True)
class ProjectionReport:
    cuts: int
    objective: float
    gap_estimate: float
    termination: str


class _LocalONS:
    def __init__(self, chart, basis, h, radius, tolerance, cut_budget, step):
        heads, tails, levels, beta, witness = chart
        self.w = np.asarray(witness, dtype=float)
        self.witness = self.w.copy()
        self.origin = np.full(len(witness), 1. / len(witness))
        self.basis = basis
        self.metric = np.eye(basis.shape[1])
        self.step = step
        self.tolerance = tolerance
        self.cut_budget = cut_budget
        self.projection = None

        # Constraints are stored in ambient coordinates for inspection, and
        # also in a tangent basis to enforce the budget equality in the solver.
        unit = np.eye(len(witness))
        normals = list(-unit)
        bounds = [-h/2] * len(witness)
        tail_mask = np.sum(unit[list(tails)], axis=0)
        for direction, lower in list(zip(unit[list(heads)], levels)) + [(tail_mask, beta)]:
            normals.extend([-direction, direction])
            bounds.extend([-float(lower)+h/8, 2*float(lower)+h/8])
        for i in heads:
            for j in tails:
                normals.append(unit[j]-unit[i])
                bounds.append(h/8)
        self.normals = np.array(normals)
        self.bounds = np.array(bounds)
        self.constr = self.normals @ basis
        self.cap = self.bounds - self.normals @ self.origin
        # An inner chart witness has this guaranteed feasible neighborhood.
        self.witness_radius = radius

    def _project(self, old, linear):
        metric = self.metric
        if len(old) == 1:
            limits = self.constr[:, 0]
            lower = max(self.cap[limits < -1.e-15] / limits[limits < -1.e-15])
            upper = min(self.cap[limits > 1.e-15] / limits[limits > 1.e-15])
            x = np.clip(old - linear/metric[0, 0], lower, upper)
            delta = x - old
            value = float(.5*(delta @ metric @ delta)+linear @ delta)
            return x, ProjectionReport(0, value, 0., "scalar clip")
        point = old - np.linalg.solve(metric, linear)
        if np.all(self.constr @ point <= self.cap):
            delta = point-old
            value = float(.5*(delta @ metric @ delta)+linear @ delta)
            return point, ProjectionReport(0, value, 0., "unconstrained minimum")

        # Minimize .5*(x-old)'A(x-old)+linear'(x-old). Feasibility cuts and
        # gradient central cuts retain an exact optimizer in real arithmetic.
        n = len(old)
        shape = np.eye(n)
        center = np.zeros(n)
        best = self.basis.T @ (self.witness-self.origin)
        delta = best-old
        best_value = float(.5*delta @ metric @ delta + linear @ delta)
        if np.all(self.constr @ old <= self.cap) and best_value > 0:
            best, best_value = old.copy(), 0.
        lower_bound = -float("inf")
        reason = "volume budget"
        cuts = 0
        for cuts in range(self.cut_budget+1):
            violations = self.constr @ center - self.cap
            idx = int(np.argmax(violations))
            if violations[idx] > 0:
                normal = self.constr[idx]
            else:
                delta = center-old
                normal = metric @ delta + linear
                value = float(.5*delta @ metric @ delta + linear @ delta)
                if value < best_value:
                    best, best_value = center.copy(), value
                half_width = np.linalg.norm(shape.T @ normal)
                lower_bound = max(lower_bound, value-half_width)
                if best_value-lower_bound <= self.tolerance:
                    reason = "ellipsoid gap"
                    break
            if cuts == self.cut_budget:
                break
            axis = shape.T @ normal
            length = np.linalg.norm(axis)
            if not isfinite(length) or length == 0:
                reason = "numerical stagnation"
                break
            unit = axis / length
            direction = shape @ unit
            center -= direction / (n+1)
            radial_change = 1 - sqrt((n-1)/(n+1))
            shape = (n/sqrt(n*n-1)) * (shape-radial_change*np.outer(direction, unit))
        return best, ProjectionReport(cuts, best_value, best_value-lower_bound, reason)

    def update(self, returns, gain):
        gradient = -(self.basis.T @ returns) / gain
        self.metric += np.outer(gradient, gradient)
        old = self.basis.T @ (self.w-self.origin)
        coords, self.projection = self._project(old, self.step*gradient)
        self.w = self.origin + self.basis @ coords


class CrashChartPortfolio:
    """Predict before observing each return row. See the paper for the bound.

    Protect the k smallest normalized returns and raise all others to gamma
    whenever they are smaller. Experts and their shares use these surrogate
    rows. Actual portfolio gains use the observed rows and log_transfer is
    the accumulated difference between surrogate and actual log wealth.
    """
    def __init__(self, d, horizon, k=1, gamma=.25):
        if any(isinstance(v, bool) or not isinstance(v, int) or v < 1
               for v in (d, horizon)):
            raise ValueError("d and horizon must be positive integers")
        if isinstance(k, bool) or not isinstance(k, int) or k < 0:
            raise ValueError("k must be a nonnegative integer")
        if not isfinite(gamma) or not 0 < gamma <= 1:
            raise ValueError("gamma must lie in (0,1]")
        self.d, self.horizon = d, horizon
        self.k, self.gamma = min(d-1, k), gamma
        self.rounds = self.clipped_rounds = 0
        self.log_wealth = 0.
        self.log_transfer = 0.
        self.surrogate_log_wealth = 0.
        self._experts = []
        self._prediction = np.full(d, 1./d)
        if 1 < d <= horizon:
            n = d-1
            basis, _ = np.linalg.qr(np.vstack((np.eye(n), -np.ones(n))))
            h = 1./(horizon+d)
            radius = h / (16*sqrt(d))
            step = 3 + 6/gamma
            spectral_bound = 1 + 4*horizon/h**2
            lipschitz = 2*spectral_bound + 2*step/h
            tolerance = 1/(64*(horizon+1)**2*spectral_bound)
            theta = tolerance / (4*(1+lipschitz))
            cut_budget = 1 + ceil(-2*n*(n+1)*log(theta*radius))
            self._experts = [_LocalONS(chart, basis, h, radius, tolerance, cut_budget, step)
                             for chart in _charts(d, horizon, self.k)]
            self._log_shares = np.full(self.chart_count, -log(self.chart_count))
            self._prediction = np.mean([p.w for p in self._experts], axis=0)

    @property
    def chart_count(self):
        return len(self._experts)

    def predict(self):
        return tuple(map(float, self._prediction))

    def update(self, returns):
        if self.rounds >= self.horizon:
            raise ValueError("horizon exhausted")
        row = np.asarray(tuple(returns), dtype=float)
        if row.shape != (self.d,) or not np.all(np.isfinite(row)) or np.min(row) < 0:
            raise ValueError("expected one finite nonnegative return per asset")
        peak = np.max(row)
        if peak <= 0:
            raise ValueError("at least one return must be positive")
        row = row / peak
        surrogate = row.copy()
        if np.count_nonzero(row < self.gamma) > self.k:
            protect = np.argsort(row, kind="stable")[:self.k]
            surrogate = np.maximum(row, self.gamma)
            surrogate[protect] = row[protect]
            self.clipped_rounds += 1
        actual = self._prediction @ row
        modeled = self._prediction @ surrogate
        log_gain = log(actual) + log(peak)
        if self._experts:
            gains = np.array([expert.w @ surrogate for expert in self._experts])
            for expert, gain in zip(self._experts, gains):
                expert.update(surrogate, gain)
            scores = self._log_shares + np.log(gains)
            shift = max(scores)
            self._log_shares = scores-shift-log(np.sum(np.exp(scores-shift)))
            self._prediction = np.exp(self._log_shares) @ np.array([p.w for p in self._experts])
        self.rounds += 1
        self.log_transfer += log(modeled/actual)
        self.surrogate_log_wealth += log(modeled) + log(peak)
        self.log_wealth += log_gain
        return log_gain

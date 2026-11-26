"""Moment-compressed VB-FTRL reference solvers. Requires Python 3.9+ and NumPy.

The sketch maintains rational moments. The optimizer uses binary64 arithmetic.
Its Frank-Wolfe gap and stopping decision refer to the compressed potential.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import ceil, fsum, isfinite, log, sqrt

import numpy as np

from pair_sketch import PairReturnSketch
from moment_sketch import MomentSketch


@dataclass(frozen=True)
class SolveReport:
    iterations: int
    objective: float
    gap: float
    target: float
    termination: str

    @property
    def target_met(self):
        return self.gap <= self.target


class _Potential:
    """Use the affine chart w[-1] = 1 - sum(w[:-1]) for all derivatives."""

    def __init__(self, sketch):
        dimension = sketch.dimension
        self.rows = np.zeros((dimension + sketch.retained_rows, dimension))
        self.rows[:dimension] = np.eye(dimension)
        self.mass = np.full(len(self.rows), 16.)
        if isinstance(sketch, PairReturnSketch):
            for index, (i, j, ratio, mass) in enumerate(sketch.weighted_pairs(), start=dimension):
                self.rows[index, i] = 1.
                if j is not None:
                    self.rows[index, j] = float(ratio)
                self.mass[index] = float(mass)
        else:
            for index, (row, mass) in enumerate(sketch.weighted_rows(), start=dimension):
                self.rows[index] = row
                self.mass[index] = float(mass)
        self.tangent_rows = self.rows[:, :-1] - self.rows[:, -1:]

    def evaluate(self, w):
        gains = self.rows @ w
        z = self.tangent_rows / gains[:, None]
        scaled = np.sqrt(self.mass)[:, None] * z
        hessian = scaled.T @ scaled
        factor = np.linalg.cholesky(hessian)
        value = -self.mass @ np.log(gains) + 7. * np.sum(np.log(np.diag(factor)))
        whitened = np.linalg.solve(factor, scaled.T)
        leverage = np.sum(whitened**2, axis=0)
        gradient = -(self.mass + 7. * leverage) @ z
        # Dropping the negative semidefinite term in the Hessian of log-det
        # gives a positive definite quasi-Newton matrix.
        curvature = hessian + z.T @ ((21. * leverage)[:, None] * z)
        return float(value), gradient, curvature


def _gap(w, tangent_gradient, floor):
    gradient = np.append(tangent_gradient, 0.)
    # The linear minimizer places all mass above the floors on argmin(g_i).
    return float((w - floor) @ (gradient - np.min(gradient)))


def _quasi_newton(sketch, initial, target, limit):
    if limit is None:
        limit = 100
    potential = _Potential(sketch)
    w = initial.copy()
    floor = float(sketch.floor)
    state = potential.evaluate(w)
    for iterations in range(limit + 1):
        value, gradient, curvature = state
        gap = _gap(w, gradient, floor)
        if gap <= target:
            return w, SolveReport(iterations, value, gap, target, "gap")
        if iterations == limit:
            return w, SolveReport(iterations, value, gap, target, "iteration limit")
        report = SolveReport(iterations, value, gap, target, "line search stalled")
        direction = np.linalg.solve(curvature, -gradient)
        step = np.append(direction, -direction.sum())
        falling = step < 0
        if not np.any(falling):
            return w, report
        alpha = min(1., .95 * np.min((w[falling] - floor) / -step[falling]))
        slope = gradient @ direction
        # Near the minimum rounding may obscure an Armijo objective decrease.
        # There we also accept a step reducing the stationarity residual.
        for _ in range(48):
            trial = w + alpha * step
            trial[-1] = 1. - fsum(trial[:-1])
            if np.min(trial) >= floor:
                trial_state = potential.evaluate(trial)
                slack = 8. * np.finfo(float).eps * max(1., abs(value))
                decrease = trial_state[0] < value + .01 * alpha * slope
                residual_decrease = (trial_state[0] <= value + slack and
                                     _gap(trial, trial_state[1], floor) < .99 * gap)
                if decrease or residual_decrease:
                    w, state = trial, trial_state
                    break
            alpha *= .5
        else:
            return w, report
    raise AssertionError("unreachable")


def _ellipsoid(sketch, initial, target, limit):
    """Central cuts on the affine hull, with interval bisection in dimension one."""
    potential = _Potential(sketch)
    d = sketch.dimension
    n = d - 1
    floor = float(sketch.floor)
    mass_bound = sketch.horizon + 16*d + 7*n
    radius = min(floor/2, target * floor / (2*mass_bound))
    planned = 1 + ceil(2*n*(n+1)*(-log(radius)))
    limit = min(planned, limit) if limit is not None else planned
    # Orthonormal columns convert Euclidean balls on the hyperplane to balls in R^n.
    basis, _ = np.linalg.qr(np.vstack((np.eye(n), -np.ones(n))))
    origin = np.full(d, 1. / d)
    center = np.zeros(n)
    shape = np.eye(n)
    best = initial.copy()
    best_value, grad, _ = potential.evaluate(best)
    best_gap = _gap(best, grad, floor)
    if best_gap <= target:
        return best, SolveReport(0, best_value, best_gap, target, "gap")
    for cut in range(limit + 1):
        w = origin + basis @ center
        w[-1] = 1. - fsum(w[:-1])
        j = int(np.argmin(w))
        if w[j] < floor:
            normal = -basis[j]
        else:
            value, grad, _ = potential.evaluate(w)
            gap = _gap(w, grad, floor)
            if gap <= target:
                return w, SolveReport(cut, value, gap, target, "gap")
            if value < best_value or (value == best_value and gap < best_gap):
                best, best_value, best_gap = w, value, gap
            normal = basis.T @ np.append(grad, 0.)
        if cut == limit:
            break
        # Store a square root of the shape to avoid subtracting nearly equal
        # covariance matrices. The ellipsoid is center + shape @ unit_ball.
        transformed = shape.T @ normal
        length = np.linalg.norm(transformed)
        if not np.isfinite(length) or length == 0.:
            return best, SolveReport(cut, best_value, best_gap, target, "numerical stagnation")
        unit = transformed / length
        axis = shape @ unit
        center -= axis / (n+1)
        if n == 1:
            shape *= .5
        else:
            shrink = 1. - sqrt((n-1) / (n+1))
            shape = n / sqrt(n*n-1) * (shape - shrink * np.outer(axis, unit))
    reason = "volume budget" if limit == planned else "iteration limit"
    return best, SolveReport(limit, best_value, best_gap, target, reason)


class StreamingVBPortfolio:
    """Predict before update. Diagnostics apply to the current prediction.

    With d > T or d = 1 the uniform rule is used and diagnostics are None.
    The target defaults to 16*floor**2 / (12*(T+1)**2). A user-supplied
    degree, target, or iteration cap can be used for speed/accuracy experiments.
    solver="quasi-newton" uses a feasible line search (100 iterations by default).
    solver="ellipsoid" uses the central-cut volume budget from the manuscript.
    A missed target remains visible on the public diagnostics object.
    """

    sketch_type = MomentSketch

    def __init__(self, d, horizon, degree=None, target=None, max_iterations=None,
                 solver="quasi-newton"):
        if not all(isinstance(v, int) and not isinstance(v, bool) and v >= 1
                   for v in (d, horizon)):
            raise ValueError("d and horizon must be positive integers")
        if (max_iterations is not None and
                (isinstance(max_iterations, bool) or not isinstance(max_iterations, int)
                 or max_iterations < 1)):
            raise ValueError("max_iterations must be a positive integer")
        if solver not in ("quasi-newton", "ellipsoid"):
            raise ValueError("unsupported solver")
        if target is not None and (not isfinite(target) or target <= 0):
            raise ValueError("target must be finite and positive")
        self.d, self.horizon = d, horizon
        self.sketch = self.sketch_type(d, horizon, degree) if 1 < d <= horizon else None
        self.solver = solver
        self.max_iterations = max_iterations
        self.rounds = 0
        self.log_wealth = 0.
        self._weights = np.full(d, 1. / d)
        self.diagnostics = None
        if self.sketch is not None:
            self.target = (float(16 * self.sketch.floor**2 / (12 * (horizon + 1)**2))
                           if target is None else float(target))
            self._optimize()

    def _optimize(self):
        solve = _ellipsoid if self.solver == "ellipsoid" else _quasi_newton
        self._weights, self.diagnostics = solve(
            self.sketch, self._weights, self.target, self.max_iterations)

    def predict(self):
        return tuple(float(w) for w in self._weights)

    def update(self, row):
        """Score the announced weights and ingest one row of raw returns."""
        if self.rounds >= self.horizon:
            raise ValueError("horizon exhausted")
        values = tuple(Fraction(x.item() if isinstance(x, np.generic) else x) for x in row)
        if len(values) != self.d or any(x < 0 for x in values) or not any(values):
            raise ValueError("expected a nonzero nonnegative row of the correct dimension")
        if self.sketch_type is PairReturnSketch and sum(x > 0 for x in values) > 2:
            raise ValueError("the pair solver accepts at most two positive coordinates")
        peak = max(values)
        normalized_gain = fsum(float(x / peak) * w for x, w in zip(values, self._weights) if x)
        gain = log(normalized_gain) + log(peak.numerator) - log(peak.denominator)
        if self.sketch is not None:
            self.sketch.add(values)
        self.rounds += 1
        self.log_wealth += gain
        if self.sketch is not None and self.rounds < self.horizon:
            self._optimize()
        return gain


class PairVBPortfolio(StreamingVBPortfolio):
    """Specialized rational sketch for at most two positive coordinates per row."""

    sketch_type = PairReturnSketch


if __name__ == "__main__":
    # Changing two-asset support, including both a very small return and a tie.
    market = [(4, 1, 0), (0, 3, 1), (1, 0, 1), (10000, 1, 0)] * 10
    model = PairVBPortfolio(3, len(market))
    gaps = []
    for row in market:
        gaps.append(model.diagnostics.gap)
        model.update(row)
    print(f"Rounds {model.rounds}, log wealth {model.log_wealth:.8f}, "
          f"retained rows {model.sketch.retained_rows}, largest numerical gap {max(gaps):.3g}.")

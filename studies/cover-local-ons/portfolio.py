"""Reference implementation of finite-horizon dyadic local ONS. Python 3.9+.

The proof uses real arithmetic. This implementation uses binary64 arithmetic,
and enumerates faces for projections with three or more assets. It is intended
for small-dimensional experiments.
"""

from itertools import product
from math import exp, fsum, isfinite, log, sqrt


def _dot(a, b):
    return fsum(x * y for x, y in zip(a, b))


def _bins(d, horizon):
    """Generate feasible dyadic boxes exactly once, using integer bounds."""
    levels = (horizon + d - 1).bit_length()
    denominator = 1 << levels
    for anchor in range(d):
        for level in range(1, min(levels, d.bit_length()) + 1):
            # The anchor is the first coordinate attaining the smallest level.
            others = [i for i in range(d) if i != anchor]
            ranges = [range(level + (i < anchor), levels + 1) for i in others]
            for choices in product(*ranges):
                indices = [level] * d
                for i, k in zip(others, choices):
                    indices[i] = k
                units = [1 << (levels - k) for k in indices]
                total = sum(units)
                if total <= denominator <= 2 * total:
                    yield tuple(u / denominator for u in units)


def _cholesky(matrix):
    n = len(matrix)
    factor = [[0.] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            residual = matrix[i][j] - _dot(factor[i][:j], factor[j][:j])
            if i == j:
                factor[i][j] = sqrt(residual)
            else:
                factor[i][j] = residual / factor[j][j]
    return factor


def _solve(factor, rhs):
    n = len(rhs)
    y = list(rhs)
    for i in range(n):
        y[i] = (y[i] - _dot(factor[i][:i], y[:i])) / factor[i][i]
    for i in reversed(range(n)):
        residual = y[i] - fsum(factor[j][i] * y[j] for j in range(i + 1, n))
        y[i] = residual / factor[i][i]
    return y


def _project(lower, z, matrix, gradient):
    """Minimize 0.5 delta' A delta + 4 g' delta over feasible z + delta."""
    d = len(lower)
    if d == 2:
        # Parameterize the line by the coordinate with smaller dyadic weight.
        i, j = (0, 1) if lower[0] <= lower[1] else (1, 0)
        slope = -lower[i] / lower[j]
        curvature = matrix[i][i] + 2 * slope * matrix[i][j] + slope**2 * matrix[j][j]
        step = -4 * (gradient[i] + slope * gradient[j]) / curvature
        lo = max(1., (1. - 2 * lower[j]) / lower[i])
        hi = min(2., (1. - lower[j]) / lower[i])
        value = min(hi, max(lo, z[i] + step))
        result = list(z)
        result[i] = value
        result[j] = (1. - lower[i] * value) / lower[j]
        return tuple(result)

    # Enumerate each face and solve the equality-constrained quadratic on it.
    # The minimizer lies in the relative interior of at least one such face.
    best_value, best = float("inf"), None
    for status in product((0, 1, 2), repeat=d):
        free = [i for i in range(d) if status[i] == 0]
        active = [i for i in range(d) if status[i] != 0]
        candidate = list(z)
        for i in active:
            candidate[i] = float(status[i])
        if free:
            target = 1. - fsum(lower[i] * candidate[i] for i in active)
            sum_free = fsum(lower[i] for i in free)
            if target < sum_free or target > 2 * sum_free:
                continue
            rhs = [-4 * gradient[i] - fsum(matrix[i][j] * (candidate[j] - z[j])
                                            for j in active) for i in free]
            factor = _cholesky([[matrix[i][j] for j in free] for i in free])
            normal = [lower[i] for i in free]
            direction = _solve(factor, rhs)
            inverse_normal = _solve(factor, normal)
            trial = [z[i] + change for i, change in zip(free, direction)]
            multiplier = (_dot(normal, trial) - target) / _dot(normal, inverse_normal)
            for i, y, v in zip(free, trial, inverse_normal):
                candidate[i] = y - multiplier * v
        if abs(_dot(lower, candidate) - 1.) > 2e-13:
            continue
        if any(value < 1. or value > 2. for value in candidate):
            continue
        delta = [value - start for value, start in zip(candidate, z)]
        value = 0.5 * _dot(delta, [_dot(row, delta) for row in matrix]) + 4 * _dot(gradient, delta)
        if value < best_value:
            best_value, best = value, tuple(candidate)
    if best is None:
        raise ArithmeticError("No numerically feasible face found")
    return best


class _Patch:
    def __init__(self, lower):
        self.lower = lower
        self.z = (1. / fsum(lower),) * len(lower)
        self.matrix = [[float(i == j) for j in range(len(lower))] for i in range(len(lower))]

    def portfolio(self):
        return tuple(a * z for a, z in zip(self.lower, self.z))

    def update(self, returns):
        scaled = [a * r for a, r in zip(self.lower, returns)]
        gain = _dot(scaled, self.z)
        gradient = [-v / gain for v in scaled]
        for i, row in enumerate(self.matrix):
            for j in range(len(row)):
                row[j] += gradient[i] * gradient[j]
        self.z = _project(self.lower, self.z, self.matrix, gradient)
        return log(gain)


class DyadicPortfolio:
    """Predict a portfolio before observing each nonnegative return vector."""

    def __init__(self, d, horizon):
        if not all(isinstance(v, int) and not isinstance(v, bool) and v >= 1
                   for v in (d, horizon)):
            raise ValueError("d and horizon must be positive integers")
        self.d, self.horizon = d, horizon
        self.rounds = 0
        self.log_wealth = 0.
        self._patches = []
        if 1 < d <= horizon:
            self._patches = [_Patch(lower) for lower in _bins(d, horizon)]
        self._log_weights = [-log(len(self._patches))] * len(self._patches) if self._patches else []
        self._portfolio = self._mix()

    @property
    def patch_count(self):
        return len(self._patches)

    def _mix(self):
        if not self._patches:
            return (1. / self.d,) * self.d
        portfolios = [patch.portfolio() for patch in self._patches]
        weights = [exp(value) for value in self._log_weights]
        return tuple(_dot(weights, column) for column in zip(*portfolios))

    def predict(self):
        return self._portfolio

    def update(self, returns):
        """Advance one round and return the log gain of the announced portfolio."""
        if self.rounds >= self.horizon:
            raise ValueError("horizon exhausted")
        returns = tuple(float(v) for v in returns)
        if len(returns) != self.d or any(v < 0 or not isfinite(v) for v in returns):
            raise ValueError("expected one finite nonnegative return per asset")
        scale = max(returns)
        if scale <= 0:
            raise ValueError("at least one return must be positive")
        normalized = [v / scale for v in returns]
        log_gain = log(_dot(self._portfolio, normalized)) + log(scale)
        if self._patches:
            updated = [w + patch.update(normalized) for w, patch in zip(self._log_weights, self._patches)]
            peak = max(updated)
            log_total = peak + log(fsum(exp(v - peak) for v in updated))
            self._log_weights = [v - log_total for v in updated]
            self._portfolio = self._mix()
        self.rounds += 1
        self.log_wealth += log_gain
        return log_gain

"""Positive streaming moment compression for returns with at most two nonzeros.

Ratios and coreset weights use Python Fractions. Operation counts in the
analysis concern exact real arithmetic; rational bit lengths and running time
of this reference code depend on the data. Oracle output uses binary64.
"""

from fractions import Fraction
from math import fsum, log, prod


def _floor_log2(value):
    """Floor of log2 for a positive Fraction, without floating conversion."""
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    if value < Fraction(2) ** exponent:
        exponent -= 1
    return exponent


class _MomentBucket:
    def __init__(self, degree):
        self.degree = degree
        self.weights = {}

    def add(self, node):
        self.weights[node] = self.weights.get(node, 0) + 1
        if len(self.weights) <= self.degree + 1:
            return

        # The highest coefficient in Lagrange interpolation of p vanishes
        # for degree(p) <= degree on degree+2 distinct nodes.
        direction = {
            x: 1 / prod(x - y for y in self.weights if y != x)
            for x in self.weights
        }
        step = min(self.weights[x] / v for x, v in direction.items() if v > 0)
        for x, v in direction.items():
            self.weights[x] -= step * v
            if self.weights[x] == 0:
                del self.weights[x]


class PairReturnSketch:
    """Normalize rows by their maximum; ties select the first asset as pivot.

    The compact weighted rows approximate the *normalized* historical losses
    and derivatives. Removed log scale factors have no effect on regret.
    A user-supplied degree enables experiments with more aggressive compression.
    """

    def __init__(self, dimension, horizon, degree=None, floor=None):
        if not isinstance(dimension, int) or dimension < 2:
            raise ValueError("dimension must be an integer at least two")
        if not isinstance(horizon, int) or horizon < 1:
            raise ValueError("horizon must be a positive integer")
        self.dimension = dimension
        self.horizon = horizon
        self.floor = (Fraction(16, 2 * (horizon + 16 * dimension + 7 * (dimension - 1)))
                      if floor is None else Fraction(floor))
        if not 0 < self.floor <= Fraction(1, dimension):
            raise ValueError("floor must allow a nonempty truncated simplex")

        if degree is None:
            # The paper's uniform tolerance for the full VB potential with
            # lambda=16 and mu=7. Extra two degrees cover Hessian numerators.
            tolerance = 16 * self.floor ** 2 / (12 * (horizon + 1) ** 2)
            hessian_scale = 7 * dimension * (dimension - 1) * horizon / (16 * self.floor ** 2)
            q = 0
            while (2 * horizon + hessian_scale * (q + 3)) > tolerance * 2 ** q:
                q += 1
            degree = q + 2
        if not isinstance(degree, int) or degree < 2:
            raise ValueError("degree must be an integer at least two")
        self.degree = degree
        self.count = 0
        self._buckets = {}
        self._singletons = {}

    def add(self, row):
        if self.count >= self.horizon:
            raise ValueError("horizon exceeded")
        if len(row) != self.dimension:
            raise ValueError("wrong row dimension")
        support = []
        for i, raw in enumerate(row):
            value = Fraction(raw)
            if value < 0:
                raise ValueError("returns must be nonnegative")
            if value:
                support.append((i, value))
        if not 1 <= len(support) <= 2:
            raise ValueError("expected one or two positive coordinates")
        pivot, peak = max(support, key=lambda item: item[1])
        if len(support) == 1:
            self._singletons[pivot] = self._singletons.get(pivot, 0) + 1
        else:
            second, value = next(item for item in support if item[0] != pivot)
            ratio = value / peak
            # The tail uses center floor/8. Each other bin [2^b, 2^(b+1))
            # has center (3/2)2^b. In both cases |(s-c) w_j/(w_i+c w_j)|
            # is <= 1/3 uniformly on the truncated simplex.
            bucket_id = None if ratio < self.floor / 4 else _floor_log2(ratio)
            key = (pivot, second, bucket_id)
            if key not in self._buckets:
                self._buckets[key] = _MomentBucket(self.degree)
            self._buckets[key].add(ratio)
        self.count += 1

    def weighted_pairs(self):
        """Yield (pivot, secondary or None, normalized ratio, positive mass)."""
        for pivot, mass in self._singletons.items():
            yield pivot, None, Fraction(0), Fraction(mass)
        for (pivot, second, _), bucket in self._buckets.items():
            for ratio, mass in bucket.weights.items():
                yield pivot, second, ratio, Fraction(mass)

    @property
    def retained_rows(self):
        return len(self._singletons) + sum(len(b.weights) for b in self._buckets.values())

    def loss_hessian(self, w):
        """Evaluate normalized cumulative loss and its ambient Hessian in float."""
        if len(w) != self.dimension or any(value <= 0 for value in w):
            raise ValueError("expected a positive portfolio of matching dimension")
        hessian = [[0.0] * self.dimension for _ in range(self.dimension)]
        terms = []
        for i, j, ratio, mass in self.weighted_pairs():
            s, weight = float(ratio), float(mass)
            denominator = float(w[i]) if j is None else float(w[i]) + s * float(w[j])
            terms.append(-weight * log(denominator))
            curvature = weight / denominator ** 2
            hessian[i][i] += curvature
            if j is not None:
                hessian[i][j] += curvature * s
                hessian[j][i] += curvature * s
                hessian[j][j] += curvature * s * s
        return fsum(terms), hessian

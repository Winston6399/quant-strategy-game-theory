"""Positive, exact-rational streaming coresets for normalized portfolio returns.

Bucket routing uses the pivot, support and coordinate bins. Polynomial
features are generated in intrinsic coordinates of the current bucket, so a
low-rank dense dataset does not require ambient multivariate polynomials.
The complexity theorem counts real arithmetic operations. Fraction arithmetic
in this reference implementation additionally pays for its operand bit lengths.
"""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import prod

from pair_sketch import PairReturnSketch, _floor_log2


def _affine_coordinates(points):
    """Choose ambient coordinates giving an injective projection on the flat."""
    origin = points[0]
    differences = [[x - y for x, y in zip(point, origin)] for point in points[1:]]
    pivots = []
    for j in range(len(origin)):
        i = len(pivots)
        pivot = next((k for k in range(i, len(differences)) if differences[k][j]), None)
        if pivot is None:
            continue
        differences[i], differences[pivot] = differences[pivot], differences[i]
        row = differences[i]
        for k in range(i + 1, len(differences)):
            if differences[k][j]:
                multiplier = differences[k][j] / row[j]
                differences[k] = [a - multiplier * b for a, b in zip(differences[k], row)]
        pivots.append(j)
        if len(pivots) == len(differences):
            break
    return pivots


def _moment_relation(points, degree):
    """Find a null vector of evaluations of all polynomials through degree."""
    count = len(points)
    if count <= degree + 1:
        # For each point, multiply one separating affine form for each
        # other point. The resulting interpolation polynomials prove rank.
        return None

    coordinates = _affine_coordinates(points)
    echelon = {}
    for power in range(degree + 1):
        for indices in combinations_with_replacement(coordinates, power):
            row = [prod((point[i] for i in indices), start=Fraction(1)) for point in points]
            for pivot in sorted(echelon):
                if row[pivot]:
                    multiple = row[pivot]
                    row = [a - multiple * b for a, b in zip(row, echelon[pivot])]
            pivot = next((j for j, element in enumerate(row) if element), None)
            if pivot is not None:
                divisor = row[pivot]
                echelon[pivot] = [a / divisor for a in row]
                if len(echelon) == count:
                    return None

    free = next(j for j in range(count) if j not in echelon)
    relation = [Fraction(0)] * count
    relation[free] = Fraction(1)
    for pivot in sorted(echelon, reverse=True):
        row = echelon[pivot]
        relation[pivot] = -sum(row[j] * relation[j] for j in range(pivot + 1, count))
    return relation


class MomentSketch:
    """Store weighted normalized d-vectors, preserving per-bucket moments.

    The only required settings are the asset count and the horizon. The rule
    makes no use of a rank bound, subspace, or sparsity level. The default
    degree is the sufficient degree from the manuscript. A supplied degree
    below this default is intended for compression experiments.
    """

    def __init__(self, dimension, horizon, degree=None, floor=None):
        # Keep the generic and specialized sketches on exactly the same floor
        # and degree schedule.
        parameters = PairReturnSketch(dimension, horizon, degree, floor)
        self.dimension = dimension
        self.horizon = horizon
        self.floor = parameters.floor
        self.degree = parameters.degree
        self.count = 0
        self._groups = {}

    def add(self, row):
        if self.count >= self.horizon:
            raise ValueError("horizon exceeded")
        if len(row) != self.dimension:
            raise ValueError("wrong row dimension")
        values = tuple(Fraction(x) for x in row)
        peak = max(values)
        if peak <= 0 or min(values) < 0:
            raise ValueError("expected a nonnegative nonzero row")
        pivot = values.index(peak)
        point = tuple(x / peak for x in values)
        # Omitting zero coordinates encodes the exact support. A positive
        # entry in the tail still appears in the key.
        labels = tuple((j, None if s < self.floor / 4 else _floor_log2(s))
                       for j, s in enumerate(point) if j != pivot and s)
        weights = self._groups.setdefault((pivot, labels), {})
        if point in weights:
            weights[point] += 1
        else:
            weights[point] = Fraction(1)
            points = list(weights)
            relation = _moment_relation(points, self.degree)
            if relation is not None:
                scale = min(weights[x] / h for x, h in zip(points, relation) if h > 0)
                for x, h in zip(points, relation):
                    weights[x] -= scale * h
                    if not weights[x]:
                        del weights[x]
                # The previous columns were independent and only one column
                # was appended. Deleting any nonzero entry of a null relation
                # therefore restores independence.
        self.count += 1

    def weighted_rows(self):
        """Yield (normalized full row, positive weight) using Fractions."""
        for weights in self._groups.values():
            yield from weights.items()

    @property
    def retained_rows(self):
        return sum(map(len, self._groups.values()))

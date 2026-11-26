"""Exact arithmetic check of the full VB gradient Orthogonal Vectors reduction.

Run with Python 3.9+ and its standard library. The small examples check the
directional statistic, including the volumetric term and a permitted oracle
perturbation. The conditional complexity statement is proved in the paper.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def inverse(matrix):
    """Gauss-Jordan elimination for an invertible rational matrix."""
    size = len(matrix)
    rows = [list(row) + [Q(i == j) for j in range(size)]
            for i, row in enumerate(matrix)]
    for i in range(size):
        j = next(j for j in range(i, size) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        pivot = rows[i][i]
        rows[i] = [x / pivot for x in rows[i]]
        for j in range(size):
            if j != i and rows[j][i]:
                factor = rows[j][i]
                rows[j] = [x - factor * y for x, y in zip(rows[j], rows[i])]
    return [row[size:] for row in rows]


def full_gradient(history, w):
    """Ambient VB gradient, with tangent basis e_i-e_last for its Hessian."""
    d = len(w)
    weighted_rows = list(history.items()) + [
        (tuple(int(i == j) for j in range(d)), 16) for i in range(d)
    ]
    gains = [dot(row, w) for row, _ in weighted_rows]
    tangent = [[(row[i] - row[-1]) / gain for i in range(d - 1)]
               for (row, _), gain in zip(weighted_rows, gains)]
    hessian = [[sum(mass * u[i] * u[j]
                    for (_, mass), u in zip(weighted_rows, tangent))
                for j in range(d - 1)] for i in range(d - 1)]
    hessian_inverse = inverse(hessian)
    leverages = [mass * dot(u, [dot(v, u) for v in hessian_inverse])
                 for (_, mass), u in zip(weighted_rows, tangent)]
    assert sum(leverages) == d - 1
    assert min(leverages) >= 0
    return [-sum((mass + 7 * leverage) * row[i] / gain
                 for (row, mass), leverage, gain in zip(weighted_rows, leverages, gains))
            for i in range(d)]


def check_instance(first_list, query, positive):
    d = len(query)
    n = len(first_list)
    k = 1000 * d
    horizon = n * k
    floor = Q(8, horizon + 23 * d - 7)
    support_size = sum(query)
    outside = d - support_size
    tangent = [Q(-outside, support_size) if included else Q(1) for included in query]
    assert sum(tangent) == 0
    history = Counter()
    for row in first_list:
        stored = tuple(floor**2 + (1 - floor**2) * value for value in row) if positive else row
        history[stored] += k
    stats = []
    noisy_stats = []
    for index, x in enumerate((floor, 2 * floor)):
        w = [(1 - outside * x) / support_size if included else x for included in query]
        assert sum(w) == 1 and min(w) >= floor
        grad = full_gradient(history, w)
        shift = (1 if index else -1) * 10**9
        shifted = [g + shift for g in grad]
        assert dot(shifted, tangent) == dot(grad, tangent)
        noisy = [g + Q((-1)**(i + index), d) / w[i] for i, g in enumerate(shifted)]
        assert sum((w[i] * (noisy[i] - grad[i] - shift))**2 for i in range(d)) <= 1
        stats.append(floor * dot(grad, tangent))
        noisy_stats.append(floor * dot(noisy, tangent))
    e = stats[1] - stats[0]
    perturbed = noisy_stats[1] - noisy_stats[0]
    actual_yes = any(dot(row, query) == 0 for row in first_list)
    assert (e > k / 4) == (perturbed > k / 4) == actual_yes
    print(f"{'positive' if positive else 'binary':8s} "
          f"{'YES' if actual_yes else 'NO ':3s}  E={float(e):10.4f}  "
          f"perturbed={float(perturbed):10.4f}  threshold={k//4}")


def main():
    query = (1, 0, 1, 0, 0)
    allowed = [row for row in product((0, 1), repeat=len(query)) if dot(row, query)]
    no_case = [allowed[j % len(allowed)] for j in range(128)]
    yes_case = no_case[:-1] + [(0, 1, 0, 0, 1)]
    print("128 input vectors, d=5, 5000 copies per vector")
    for positive in (False, True):
        check_instance(no_case, query, positive)
        check_instance(yes_case, query, positive)


if __name__ == "__main__":
    main()

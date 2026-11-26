"""Reproduce the two-return sketch and dense lower-bound numerical examples.

Run with python -B benchmark_compression.py. Standard library only.
"""

from fractions import Fraction
from math import comb, fsum, log, log1p

from pair_sketch import PairReturnSketch


def moments(points, degree):
    """Compute exact sums of powers 0 through degree of weighted rationals."""
    totals = [Fraction(0) for _ in range(degree + 1)]
    for ratio, weight in points:
        term = weight
        for order in range(degree + 1):
            totals[order] += term
            term *= ratio
    return totals


def pair_example(n=128):
    ratios = [Fraction(n + j, 2 * n) for j in range(n)]
    sketch = PairReturnSketch(2, n)
    for ratio in ratios:
        sketch.add((1, ratio))
    retained = [(ratio, mass) for _, _, ratio, mass in sketch.weighted_pairs()]
    full_moments = moments(((r, Fraction(1)) for r in ratios), sketch.degree)
    compressed_moments = moments(retained, sketch.degree)
    assert compressed_moments == full_moments
    assert len(retained) < n and all(mass > 0 for _, mass in retained)

    max_loss, max_hessian = 0., 0.
    ports = [i / 20 for i in range(1, 20)]
    for p in ports:
        assert min(p, 1 - p) >= float(sketch.floor)
        loss, hessian = sketch.loss_hessian((p, 1 - p))
        nodes = [float(r) for r in ratios]
        gains = [p + r * (1 - p) for r in nodes]
        exact_scan_loss = fsum(-log(gain) for gain in gains)
        max_loss = max(max_loss, abs(exact_scan_loss - loss))
        for i, j in ((0, 0), (0, 1), (1, 1)):
            scan_entry = fsum(r ** (i + j) / gain**2 for r, gain in zip(nodes, gains))
            max_hessian = max(max_hessian, abs(scan_entry - hessian[i][j]))
    print(f"Distinct rows {n}, retained {len(retained)}, default degree {sketch.degree}")
    print(f"All {len(full_moments)} rational moments agree exactly")
    print(f"Across {len(ports)} test portfolios: max absolute binary64 loss difference "
          f"{max_loss:.6g}, max absolute Hessian entry difference {max_hessian:.6g}")


def dense_example(m):
    n, d = comb(2 * m, m), 2 * m
    a = Fraction(8, n + 16 * d + 7 * (d - 1))
    assert 6 * m * a <= 1
    delta = 4 * (n - 1) * m**4 * a**2
    c0 = log(4. / 3.)
    # For any fixed query S there are binom(m,h)^2 rows with |S cap R|=h.
    # The second difference of -log(gain) is -log(1-(slope*a/mid_gain)^2).
    off_diagonal = []
    for h in range(m):
        slope = 2 * h - m
        mid_gain = Fraction(m - h, m) + 2 * a * slope
        ratio = float(a * slope / mid_gain)
        off_diagonal.append(comb(m, h)**2 * -log1p(-ratio**2))
    row_sum = fsum(off_diagonal)
    assert row_sum <= float(delta)
    print(f"m={m}, T={n}, c0-delta={c0 - float(delta):.9f}, "
          f"c0-grouped off-diagonal sum={c0-row_sum:.9f}")


if __name__ == "__main__":
    pair_example()
    for dimension_parameter in (14, 20):
        dense_example(dimension_parameter)

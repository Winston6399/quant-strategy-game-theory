"""Exact two-asset checks of the positive-price comparison. Standard library."""
from fractions import Fraction as F
from itertools import product


def multiply_linear(coeffs, row):
    low, high = row
    result = [F(0)] * (len(coeffs) + 1)
    for i, c in enumerate(coeffs):
        result[i] += low * c
        result[i + 1] += (high - low) * c
    return result


def integral(coeffs, end=F(1)):
    return sum(c * end ** (j + 1) / (j + 1) for j, c in enumerate(coeffs))


def stats(coeffs, row):
    z = integral(coeffs)
    mean = integral(multiply_linear(coeffs, row)) / z
    if row[0] == row[1]:
        return z, mean, F(0)
    cross = (mean - row[0]) / (row[1] - row[0])
    centered = (row[0] - mean, row[1] - mean)
    # The integral of the centered gain vanishes on [0,1].
    mad = 2 * abs(integral(multiply_linear(coeffs, centered), cross)) / z
    return z, mean, mad / mean


def check(sequence):
    d_plus_n = len(sequence) + 2
    L = 16 * d_plus_n**3
    posteriors = [[F(1)] for _ in range(3)]
    for n, row in enumerate(sequence):
        uniform_shift = tuple(x + F(1, L) for x in row)
        rounded = tuple(F((L*x).__floor__() + 1, L) for x in row)
        rows = (row, uniform_shift, rounded)
        stats_now = [stats(c, r) for c, r in zip(posteriors, rows)]
        z, mu, rho = stats_now[0]
        assert mu >= F(1, d_plus_n)
        for z_new, nu, _ in stats_now[1:]:
            assert z / z_new >= (1 + F(d_plus_n, L)) ** (-n)
            assert nu <= F(9, 8)*mu
        assert stats_now[1][2] >= F(5, 12) * rho
        assert stats_now[2][2] >= F(5, 12) * rho - F(d_plus_n, L)
        posteriors = [multiply_linear(c, r) for c, r in zip(posteriors, rows)]


if __name__ == "__main__":
    alphabet = [(F(0),F(1)), (F(1),F(0)), (F(1),F(1)),
                (F(1),F(1,3)), (F(2,7),F(1))]
    for suffix in product(alphabet, repeat=3):
        check(tuple(alphabet[:2]) + suffix)
    print("125 five-round streams passed exact positive-price checks")

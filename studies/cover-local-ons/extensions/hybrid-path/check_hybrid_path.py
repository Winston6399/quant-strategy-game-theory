"""Exact finite checks for the identities in hybrid-path.tex."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def check_sampling(weights, k):
    d = len(weights)
    outcomes = list(combinations(range(d), k))
    gains = [sum(weights[i] for i in s) for s in outcomes]
    mean = Q(k, d)
    assert sum(gains) / len(outcomes) == mean
    variance = sum((y - mean) ** 2 for y in gains) / len(outcomes)
    formula = Q(k * (d - k), d * (d - 1)) * sum(
        (w - Q(1, d)) ** 2 for w in weights
    )
    assert variance == formula
    return len(gains)


def check_library(weights, k, rays):
    d = len(weights)
    assert all(Q(1, 2*d) <= w <= Q(3, 2*d) for w in weights)
    for ray in rays:
        top = set(sorted(range(d), key=ray.__getitem__, reverse=True)[:6*k])
        price = sum(w * h for w, h in zip(weights, ray))
        successes = 0
        for s in combinations(range(d), k):
            h_min = min(ray[i] for i in s)
            if h_min and price <= 2 * h_min * sum(weights[i] for i in s):
                assert top.issuperset(s)
                successes += 1
        assert successes <= comb(min(6*k, d), k)


if __name__ == "__main__":
    d, k = 36, 3
    uniform = [Q(1, d)] * d
    near = [Q(1, 2*d), Q(3, 2*d)] * (d//2)
    concentrated = [Q(1, 2)] + [Q(1, 2*(d-1))] * (d-1)
    for weights in (uniform, near, concentrated):
        outcomes = check_sampling(weights, k)
    rays = [[int(i < n) for i in range(d)] for n in (3, 6, 18, 19)]
    rays.append([1 + i % 7 for i in range(d)])
    for weights in (uniform, near):
        check_library(weights, k, rays)
    print(f"Verified mean and variance on {outcomes} supports per portfolio.")
    print("Verified all successful covers for two portfolios and five rays each.")

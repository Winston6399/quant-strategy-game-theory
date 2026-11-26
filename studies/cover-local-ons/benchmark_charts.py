"""Deterministic two-asset examples. Run: python -B benchmark_charts.py

Regret is hindsight log wealth minus the algorithm's log wealth (natural
logarithms). These synthetic sequences illustrate the algorithm and its scale.
"""

from math import fsum, inf, log
from random import Random

from portfolio import DyadicPortfolio


def offline_optimum(history):
    """Find the two-asset optimum by derivative bisection to float resolution."""
    def derivative(x):
        terms = []
        for a, b in history:
            gain = x * a + (1. - x) * b
            if gain == 0:
                return inf if x == 0 else -inf
            terms.append((a - b) / gain)
        return fsum(terms)

    if derivative(0.) <= 0.:
        weight = 0.
    elif derivative(1.) >= 0.:
        weight = 1.
    else:
        lo, hi = 0., 1.
        while True:
            mid = (lo + hi) / 2
            if mid in (lo, hi):
                weight = mid
                break
            value = derivative(mid)
            if value == 0:
                weight = mid
                break
            if value > 0:
                lo = mid
            else:
                hi = mid
    return fsum(log(weight * a + (1. - weight) * b) for a, b in history)


def make_markets(horizon):
    rng = Random(20261124)
    one_hot = [(0., 1.) if i % 4 == 0 else (1., 0.) for i in range(horizon)]
    dense = [(rng.uniform(.3, 2.), rng.uniform(.2, 1.7)) for _ in range(horizon)]
    extreme = [(1e-12, 1.) if rng.randrange(5) < 2 else (1., 1e-12)
               for _ in range(horizon)]
    switch = [(1., .05)] * (horizon // 2) + [(.05, 1.)] * (horizon - horizon // 2)
    return {"one-hot": one_hot, "dense": dense, "extreme": extreme, "switch": switch}


def main():
    print("market   horizon  charts     log regret")
    for horizon in (64, 256, 1024):
        for name, history in make_markets(horizon).items():
            model = DyadicPortfolio(2, horizon)
            for returns in history:
                model.update(returns)
            regret = offline_optimum(history) - model.log_wealth
            print(f"{name:7}  {horizon:7}  {model.patch_count:6}  {regret:13.6f}")


if __name__ == "__main__":
    main()

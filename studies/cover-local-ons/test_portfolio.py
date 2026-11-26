"""Run with python -m unittest -v test_portfolio in this directory."""

import itertools
import math
import random
import unittest

from portfolio import DyadicPortfolio, _bins, _dot, _project


def best_two_asset_log_wealth(history):
    """Independent offline solver using the monotone derivative on (0, 1)."""
    lo, hi = 0., 1.
    for _ in range(50):
        p = (lo + hi) / 2
        derivative = math.fsum((a - b) / (p * a + (1 - p) * b) for a, b in history)
        if derivative > 0:
            lo = p
        else:
            hi = p
    def score(p):
        gains = [p * a + (1 - p) * b for a, b in history]
        return sum(map(math.log, gains)) if min(gains) > 0 else -math.inf
    return max(score(p) for p in (0., 1., (lo + hi) / 2))


def run(history):
    strategy = DyadicPortfolio(len(history[0]), len(history))
    for returns in history:
        portfolio = strategy.predict()
        assert min(portfolio) >= 0 and abs(sum(portfolio) - 1.) < 1e-12
        log_gain = strategy.update(returns)
        assert abs(log_gain - math.log(_dot(portfolio, returns))) < 1e-12
    return strategy


class PortfolioTests(unittest.TestCase):
    def test_bins_match_brute_force(self):
        for d in (2, 3, 4):
            for t in (4, 8, 17):
                levels = (t + d - 1).bit_length()
                brute = {a for a in itertools.product([2.**-k for k in range(1, levels + 1)], repeat=d)
                         if sum(a) <= 1 <= 2 * sum(a)}
                found = list(_bins(d, t))
                self.assertEqual(len(found), len(brute))
                self.assertEqual(set(found), brute)

    def test_projection_three_assets_known_solution(self):
        lower = (.25, .25, .25)
        initial = (4 / 3,) * 3
        matrix = [[1., 0., 0.], [0., 1., 0.], [0., 0., 1.]]
        for gradient, expected in [
                ((0., 0., 0.), initial),
                ((1., 0., 0.), (1., 1.5, 1.5)),
                ((-1., 1., 1.), (2., 1., 1.))]:
            result = _project(lower, initial, matrix, gradient)
            for actual, target in zip(result, expected):
                self.assertAlmostEqual(actual, target, places=12)

    def test_projection_first_order_condition(self):
        rng = random.Random(312)
        for d, lower in [(2, (.125, .5)), (3, (.25, .125, .25)),
                         (4, (.25, .125, .0625, .125))]:
            z = (1 / sum(lower),) * d
            for _ in range(8):
                rows = [[rng.uniform(-1, 1) for _ in range(d)] for _ in range(d)]
                matrix = [[_dot(a, b) + float(i == j) for j, b in enumerate(rows)] for i, a in enumerate(rows)]
                gradient = [rng.uniform(-2, 2) for _ in range(d)]
                result = _project(lower, z, matrix, gradient)
                delta = [y - x for x, y in zip(z, result)]
                normal = [_dot(row, delta) + 4 * g for row, g in zip(matrix, gradient)]
                # The first-order inequality on every vertex is sufficient.
                for free in range(d):
                    others = [i for i in range(d) if i != free]
                    for endpoints in itertools.product((1., 2.), repeat=d - 1):
                        vertex = [0.] * d
                        for i, end in zip(others, endpoints):
                            vertex[i] = end
                        vertex[free] = (1 - _dot(lower, vertex)) / lower[free]
                        if 1 <= vertex[free] <= 2:
                            direction = [v - y for v, y in zip(vertex, result)]
                            self.assertGreaterEqual(_dot(normal, direction), -1e-10)

    def test_mixture_wealth_identity(self):
        strategy = DyadicPortfolio(3, 11)
        patch_wealths = [1.] * strategy.patch_count
        rng = random.Random(584)
        for _ in range(11):
            returns = [rng.choice([0., 1., 1.75]) for _ in range(2)] + [.3]
            for j, p in enumerate(strategy._patches):
                patch_wealths[j] *= _dot(p.portfolio(), returns)
            strategy.update(returns)
            self.assertAlmostEqual(math.exp(strategy.log_wealth),
                                   sum(patch_wealths) / len(patch_wealths), places=12)

    def test_offline_oracle_and_regret(self):
        history = [(1., 0.)] * 20 + [(0., 1.)] * 8
        oracle = 20 * math.log(20 / 28) + 8 * math.log(8 / 28)
        self.assertAlmostEqual(best_two_asset_log_wealth(history), oracle, places=12)
        rng = random.Random(931)
        general = [(rng.expovariate(1.), rng.expovariate(1.)) for _ in range(75)]
        for market in [history, general, [(0., 2.)] * 25, [(1., 1.)] * 16]:
            strategy = run(market)
            t = len(market)
            bound = 2 + math.log(strategy.patch_count) + 2 / 8 + 4 * math.log1p(t / 2)
            regret = best_two_asset_log_wealth(market) - strategy.log_wealth
            self.assertLessEqual(regret, bound + 1e-12)

    def test_scale_invariance(self):
        a, b = DyadicPortfolio(2, 5), DyadicPortfolio(2, 5)
        for scale in (1e-100, 1e100, 1., .01, 1e50):
            a.update((1., 3.))
            b.update((scale, 3 * scale))
            for p, q in zip(a.predict(), b.predict()):
                self.assertAlmostEqual(p, q, places=14)

    def test_short_horizon_and_invalid_returns(self):
        for d, t in [(1, 11), (4, 2)]:
            strategy = DyadicPortfolio(d, t)
            self.assertEqual(strategy.predict(), (1 / d,) * d)
            for _ in range(t):
                self.assertEqual(strategy.update([1.] * d), 0.)
            with self.assertRaises(ValueError):
                strategy.update([1.] * d)
        strategy = DyadicPortfolio(2, 3)
        for returns in [(0., 0.), (float("inf"), 1.), (1.,), (2., -1.)]:
            with self.assertRaises(ValueError):
                strategy.update(returns)
        self.assertEqual(strategy.rounds, 0)


if __name__ == "__main__":
    unittest.main()

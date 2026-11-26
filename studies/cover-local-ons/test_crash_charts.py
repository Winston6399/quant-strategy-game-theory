"""Geometry and wealth checks for the dense-return chart algorithm."""
import itertools
import math
import unittest
from fractions import Fraction

import numpy as np

from crash_charts import CrashChartPortfolio, _charts


def vertices(expert):
    """Independent exhaustive vertex calculation, for small test charts."""
    d = len(expert.w)
    answer = []
    for selected in itertools.combinations(range(len(expert.bounds)), d-1):
        ids = list(selected)
        mat = np.vstack((np.ones(d), expert.normals[ids]))
        if np.linalg.matrix_rank(mat) < d:
            continue
        vertex = np.linalg.solve(mat, np.r_[1., expert.bounds[ids]])
        if np.all(expert.normals @ vertex <= expert.bounds+1.e-10):
            answer.append(vertex)
    return np.array(answer)


class CrashChartTests(unittest.TestCase):
    def test_inner_coverage_and_witness(self):
        d, t, k = 4, 12, 2
        catalog = list(_charts(d, t, k))
        h = Fraction(1, d+t)
        for weights in itertools.product(range(1, d+t), repeat=d-1):
            last = d+t-sum(weights)
            if last < 1:
                continue
            w = [x*h for x in (*weights, last)]
            heads = tuple(sorted(sorted(range(d), key=lambda i: -w[i])[:k]))
            tau = sum(w[j] for j in range(d) if j not in heads)
            self.assertTrue(any(H == heads and z <= tau <= 2*z and all(
                a <= w[i] <= 2*a for i, a in zip(H, l))
                for H, _, l, z, _ in catalog))
        for heads, tails, lower, beta, w in catalog:
            self.assertEqual(sum(w), 1)
            self.assertTrue(all(x >= h for x in w))
            self.assertTrue(all(w[i] >= w[j] for i in heads for j in tails))
            self.assertTrue(all(x <= w[i] <= 2*x for i, x in zip(heads, lower)))
            self.assertTrue(beta <= sum(w[j] for j in tails) <= 2*beta)

    def test_vertex_gain_ratio_and_inball(self):
        strategy = CrashChartPortfolio(3, 7, k=1, gamma=.3)
        rows = [np.array(x) for x in itertools.product((0., .3, 1.), repeat=3)
                if max(x) == 1 and x.count(0.) <= 1]
        for p in strategy._experts:
            tol = 1.e-14
            slack = p.bounds-p.normals @ p.witness
            self.assertTrue(np.all(slack + tol >= p.witness_radius*np.linalg.norm(p.constr, axis=1)))
            V = vertices(p)
            self.assertGreater(len(V), 0)
            for r in rows:
                gains = V @ r
                self.assertLessEqual(max(gains)/min(gains), p.step)

    def test_three_asset_projection_objective(self):
        strategy = CrashChartPortfolio(3, 5, k=1)
        r = np.array((.001, 1., .5))
        p = strategy._experts[0]
        old = p.w.copy()
        gradient = -r / (r @ old)
        p.update(r, r @ old)
        self.assertTrue(np.all(p.normals @ p.w <= p.bounds+1.e-12))
        delta = p.basis.T @ (p.w-old)
        normal = p.basis @ (p.metric @ delta) + p.step*gradient
        gap = max((p.w-vertices(p)) @ normal)
        self.assertLess(gap, 2.e-5)
        self.assertLessEqual(p.projection.cuts, p.cut_budget)

    def test_actual_and_surrogate_wealth(self):
        history = [(0., .3, 1.), (0., .02, 5.), (1., 2., 1.), (1., 0., 0.)]
        strategy = CrashChartPortfolio(3, len(history), k=1, gamma=.25)
        capitals = np.ones(strategy.chart_count)
        actual_log = 0.
        bound = 0.
        h = 1./(3+len(history))
        for returns in history:
            r = np.array(returns)
            rhat = np.maximum(r, max(r)*.25)
            protected = np.argmin(r)
            rhat[protected] = r[protected]
            weights = strategy.predict()
            capitals *= [p.w @ rhat for p in strategy._experts]
            actual_log += math.log(np.dot(weights, r))
            second = sorted(r/max(r))[1]
            bound += min(math.log(2/h), max(0., math.log(.25/second)) if second else math.inf)
            result = strategy.update(returns)
            self.assertAlmostEqual(result, math.log(np.dot(weights, r)), places=12)
            self.assertAlmostEqual(strategy.surrogate_log_wealth, math.log(np.mean(capitals)), places=12)
            self.assertAlmostEqual(strategy.log_wealth, actual_log, places=12)
            self.assertAlmostEqual(strategy.log_transfer, math.log(np.mean(capitals))-actual_log, places=12)
            self.assertLessEqual(strategy.log_transfer, bound+1.e-12)
        self.assertEqual(strategy.clipped_rounds, 2)
        self.assertGreater(strategy.log_transfer, 0)

    def test_corner_cases(self):
        for d, t, k in [(1, 5, 2), (4, 2, 1), (2, 6, 0), (2, 4, 3)]:
            strategy = CrashChartPortfolio(d, t, k)
            for _ in range(t):
                strategy.update([2.] * d)
                self.assertAlmostEqual(sum(strategy.predict()), 1., places=13)
                self.assertEqual(strategy.log_transfer, 0.)
            with self.assertRaises(ValueError):
                strategy.update([2.] * d)
        strategy = CrashChartPortfolio(3, 5)
        for row in [(0., 0., 0.), (1., -1., .3), (1.,), (math.inf, 1., 1.)]:
            with self.assertRaises(ValueError):
                strategy.update(row)
        self.assertEqual(strategy.rounds, 0)


if __name__ == "__main__":
    unittest.main()

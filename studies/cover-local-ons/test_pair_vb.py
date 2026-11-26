import math
import unittest
from fractions import Fraction

import numpy as np

from pair_sketch import PairReturnSketch
from pair_vb import PairVBPortfolio, StreamingVBPortfolio, _Potential


def dense_potential(w, history):
    """Direct historical sum and log determinant, independent of the sketch."""
    d = len(w)
    hessian = 16. * np.diag(1. / w**2)
    loss = -16. * sum(np.log(w))
    for raw in history:
        row = np.asarray(raw, dtype=float)
        row /= max(row)
        gain = row @ w
        loss -= math.log(gain)
        hessian += np.outer(row, row) / gain**2
    basis = np.vstack((np.eye(d - 1), -np.ones(d - 1)))
    sign, logdet = np.linalg.slogdet(basis.T @ hessian @ basis)
    assert sign > 0
    return loss + 3.5 * logdet


class PairVBTests(unittest.TestCase):
    def test_compressed_potential_and_gradient(self):
        sketch = PairReturnSketch(3, 60, degree=9)
        history = []
        for t in range(60):
            row = [0] * 3
            row[t % 3], row[(t+1) % 3] = 300, 151 + t
            history.append(row)
            sketch.add(row)
        self.assertLess(sketch.retained_rows, len(history))
        w = np.array([.22, .33, .45])
        actual, gradient, curvature = _Potential(sketch).evaluate(w)
        self.assertAlmostEqual(actual, dense_potential(w, history), delta=2e-9)
        for j in range(2):
            step = np.zeros(3)
            step[j], step[-1] = 1e-6, -1e-6
            numerical = (dense_potential(w+step, history) -
                         dense_potential(w-step, history)) / 2e-6
            self.assertAlmostEqual(gradient[j], numerical, delta=2e-6)
        self.assertGreater(np.min(np.linalg.eigvalsh(curvature)), 0.)

    def test_prediction_and_dense_scalar_solution(self):
        market = [(1, 0), (1, Fraction(3, 8)), (0, 12), (7, 1)] * 6
        model = PairVBPortfolio(2, len(market), target=1e-9)
        log_wealth = 0.
        for t, row in enumerate(market):
            w = np.array(model.predict())
            self.assertAlmostEqual(w.sum(), 1.)
            self.assertTrue(model.diagnostics.target_met, model.diagnostics)
            # Independently minimize the two-asset full-history objective via ternary search.
            lo, hi = .001, .999
            def value(p):
                return dense_potential(np.array([p, 1.-p]), market[:t])
            for _ in range(50):
                left, right = (2*lo + hi)/3, (lo + 2*hi)/3
                if value(left) <= value(right):
                    hi = right
                else:
                    lo = left
            self.assertAlmostEqual(w[0], (lo + hi)/2, delta=2e-7)
            log_wealth += math.log(w @ np.asarray(row, dtype=float))
            model.update(row)
        self.assertAlmostEqual(log_wealth, model.log_wealth)

    def test_diagnostics_expose_iteration_limit(self):
        model = PairVBPortfolio(3, 10, target=1e-15, max_iterations=1)
        model.update([2, 0, 0])
        self.assertFalse(model.diagnostics.target_met)
        self.assertEqual(model.diagnostics.iterations, 1)
        self.assertGreater(model.diagnostics.gap, 0.)

    def test_uniform_and_invalid(self):
        model = PairVBPortfolio(4, 2)
        self.assertIsNone(model.sketch)
        self.assertIsNone(model.diagnostics)
        for row in ([0]*4, [1, 2, 3, 0], [-1, 1, 0, 0]):
            with self.assertRaises(ValueError):
                model.update(row)
        self.assertEqual(model.rounds, 0)
        self.assertAlmostEqual(model.update([0, 4, 0, 0]), 0.)
        self.assertEqual(model.predict(), (.25,) * 4)
        model.update([1, 1, 0, 0])
        with self.assertRaises(ValueError):
            model.update([1, 1, 0, 0])

    def test_general_sparse_and_low_rank_streams(self):
        sparse = []
        dense = []
        for j in range(30):
            row = [0] * 5
            for k, value in enumerate((24, 10 + j % 5, 9)):
                row[(j+k) % 5] = value
            sparse.append(row)
            # These strictly positive points are in a common rank-two space.
            dense.append([200, 140+j, 115+j, 164, 135])
        for history in (sparse, dense):
            model = StreamingVBPortfolio(5, len(history), degree=4, target=1e-8)
            for t, row in enumerate(history):
                w = np.array(model.predict())
                self.assertGreaterEqual(w.min(), float(model.sketch.floor))
                self.assertAlmostEqual(sum(w), 1.)
                self.assertTrue(model.diagnostics.target_met, model.diagnostics)
                self.assertAlmostEqual(model.diagnostics.objective,
                                       dense_potential(w, history[:t]), delta=1e-5)
                self.assertAlmostEqual(model.update(row), math.log(w @ row))
            self.assertLess(model.sketch.retained_rows, len(history))

    def test_ellipsoid_and_bisection(self):
        for d in (2, 3):
            row = [1] + [0] * (d-1)
            ellipsoid = StreamingVBPortfolio(d, 8, target=1e-5, solver="ellipsoid")
            reference = StreamingVBPortfolio(d, 8, target=1e-10)
            for _ in range(3):
                ellipsoid.update(row)
                reference.update(row)
                report = ellipsoid.diagnostics
                self.assertTrue(report.target_met, report)
                self.assertEqual(report.termination, "gap")
                self.assertGreater(report.iterations, 0)
                np.testing.assert_allclose(ellipsoid.predict(), reference.predict(), atol=1e-6)
        limited = StreamingVBPortfolio(3, 8, solver="ellipsoid", max_iterations=1)
        limited.update([1, 0, 0])
        self.assertEqual(limited.diagnostics.termination, "iteration limit")
        self.assertFalse(limited.diagnostics.target_met)


if __name__ == "__main__":
    unittest.main()

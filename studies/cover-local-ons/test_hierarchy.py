from fractions import Fraction
from itertools import combinations_with_replacement
import unittest

import numpy as np

from hierarchy import HierarchyPortfolio, _WeightedView, _peel, _reduce
from pair_vb import _quasi_newton


def dense_stream(length):
    return [(1024, 980 + 17*j % 37, 985 + 7*j*j % 31) for j in range(length)]


class HierarchyTests(unittest.TestCase):
    def test_peeling_and_local_moments(self):
        anchor = np.array([.375, .25, .375])
        rows = [(Fraction(1), Fraction(28+i, 40), Fraction(27+j, 40))
                for i in range(5) for j in range(5)]
        rare = (Fraction(1), Fraction(0), Fraction(0))
        high, low = _peel(rows + [rare], anchor, .22)
        self.assertIn(len(rows), high)
        self.assertGreater(len(low), 6)
        source = [rows[i] for i in low]
        reduced = _reduce(source, anchor, 2)
        self.assertLessEqual(len(reduced), 6)
        self.assertTrue(all(weight > 0 for _, weight in reduced))
        center = tuple(Fraction(float(x)) for x in anchor)
        def moment(weighted, powers):
            result = Fraction(0)
            for row, mass in weighted:
                gain = sum(x*y for x, y in zip(row, center))
                term = mass
                for i in powers:
                    term *= row[i] / gain
                result += term
            return result
        original = [(row, 1) for row in source]
        for degree in range(3):
            for powers in combinations_with_replacement(range(3), degree):
                self.assertEqual(moment(original, powers), moment(reduced, powers))

    def test_schedule_and_full_history_predictions(self):
        horizon = 35
        learner = HierarchyPortfolio(3, horizon, levels=2, moment_degree=2,
                                     peel_threshold=1., solve_target=1.e-8)
        self.assertEqual(learner.block_lengths, (16, 4))
        baseline = np.full(3, 1/3)
        seen = []
        compressed = False
        for t, row in enumerate(dense_stream(horizon)):
            w = np.array(learner.predict())
            view = _WeightedView(3, learner.floor, seen, tuple(range(t)), ())
            baseline, _ = _quasi_newton(view, baseline, 1.e-9, 100)
            np.testing.assert_allclose(w, baseline, atol=2.e-7, rtol=0)
            stamp, indices, atoms = learner._source(1, t)
            self.assertEqual(stamp, max(0, (t//4 - 1)*4))
            self.assertTrue(all(i < t for i in indices))
            self.assertEqual(len(indices) + sum(m for _, m in atoms), t)
            compressed |= len(indices) + len(atoms) < t
            seen.append(tuple(Fraction(x, max(row)) for x in row))
            gain = learner.update(row)
            self.assertAlmostEqual(gain, np.log(w @ np.array(row)), places=12)
            for level in learner.snapshots:
                for snapshot in level.values():
                    self.assertEqual(snapshot.mass, snapshot.timestamp)
                    self.assertTrue(all(i < snapshot.timestamp for i in snapshot.high))
        self.assertTrue(compressed)
        # The parent born at 16 will not appear in a child until a job born
        # at time 32 finishes. Here that deadline lies beyond the horizon.
        self.assertFalse(any(s.parent_timestamp for s in learner.snapshots[1].values()))

    def test_published_parent_protection(self):
        learner = HierarchyPortfolio(3, 50, levels=2, moment_degree=2,
                                     peel_threshold=1., solve_target=1.e-8)
        market = dense_stream(50)
        copy = HierarchyPortfolio(3, 50, levels=2, moment_degree=2,
                                  peel_threshold=1., solve_target=1.e-8)
        for t in range(37):
            np.testing.assert_equal(learner.predict(), copy.predict())
            learner.update(market[t])
            copy.update(market[t])
        parent = learner.snapshots[0][16]
        child = learner.snapshots[1][32]
        self.assertEqual(child.parent_timestamp, 16)
        self.assertTrue(parent.representatives)
        self.assertEqual(child.representatives[:len(parent.representatives)], parent.representatives)
        self.assertEqual(learner._source(1, 36)[0], 32)
        old_parent = parent.representatives
        learner.update((1, 0, 0))
        copy.update((0, 0, 1))
        self.assertEqual(learner.snapshots[0][16].representatives, old_parent)
        self.assertEqual(copy.snapshots[1][32].representatives, child.representatives)
        self.assertGreater(np.linalg.norm(np.array(learner.predict()) - copy.predict()), 1.e-5)

    def test_uniform_branch_and_validation(self):
        learner = HierarchyPortfolio(3, 2)
        self.assertEqual(learner.predict(), (1/3,) * 3)
        with self.assertRaises(ValueError):
            learner.update((0, 0, 0))
        self.assertFalse(learner.history)
        learner.update((1, 2, 0))
        learner.update((1, 0, 3))
        with self.assertRaises(ValueError):
            learner.update((1, 1, 1))


if __name__ == "__main__":
    unittest.main()

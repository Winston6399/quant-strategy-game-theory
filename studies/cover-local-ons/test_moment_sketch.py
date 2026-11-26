import unittest
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod

from moment_sketch import MomentSketch
from pair_sketch import PairReturnSketch


def assert_moments(test, sketch, points):
    weighted = list(sketch.weighted_rows())
    test.assertTrue(all(mass > 0 and x in points for x, mass in weighted))
    for power in range(sketch.degree + 1):
        for indices in combinations_with_replacement(range(sketch.dimension), power):
            def value(x):
                return prod(x[i] for i in indices)
            test.assertEqual(sum(mass * value(x) for x, mass in weighted),
                             sum(value(x) for x in points))


class MomentSketchTests(unittest.TestCase):
    def test_quadratic_bivariate_grid_at_every_prefix(self):
        sketch = MomentSketch(3, 20, degree=2)
        points = []
        for u in range(4):
            for v in range(4):
                x = (F(1), F(51 + 6*u, 100), F(57 + 9*v, 100))
                points.append(x)
                sketch.add([z * len(points) for z in x])
                assert_moments(self, sketch, points)
                self.assertLessEqual(sketch.retained_rows, 6)
        self.assertEqual(len(points), 16)
        self.assertLess(sketch.retained_rows, len(set(points)))

    def test_dense_unknown_rank_three(self):
        # The first group of coordinates varies along only one direction.
        # A second affine dimension emerges midway through the stream.
        sketch = MomentSketch(9, 32, degree=2)
        points = []
        for v in range(4):
            for u in range(5):
                x = (F(1), F(3, 4), F(33, 50), F(60+u, 100), F(70-u, 100),
                     F(63+v, 100), F(55+u+v, 100), F(72+u-v, 100), F(64+2*v, 100))
                points.append(x)
                sketch.add(x)
                self.assertLessEqual(sketch.retained_rows, 3 if v == 0 else 6)
        assert_moments(self, sketch, points)
        self.assertLess(sketch.retained_rows, len(set(points)))

    def test_support_tails_duplicates_and_scales(self):
        sketch = MomentSketch(4, 24, degree=2, floor=F(1, 20))
        points = []
        for u in range(1, 7):
            common = F(61+u, 100)
            for tiny in [F(0), F(1, 4096)]:
                x = (F(1), F(0), tiny, common)
                points.append(x)
                sketch.add([z * u for z in x])
        x = (F(1), F(1), F(0), F(0))
        points.extend([x, x])
        sketch.add(x)
        sketch.add([z * 3 for z in x])
        weighted = list(sketch.weighted_rows())
        self.assertEqual(sum(m for x, m in weighted if x[2] > 0), 6)
        self.assertEqual(sketch.retained_rows, 7)
        assert_moments(self, sketch, points)

    def test_input_and_shared_degree(self):
        sketch = MomentSketch(3, 1)
        pair = PairReturnSketch(3, 1)
        self.assertEqual((sketch.degree, sketch.floor), (pair.degree, pair.floor))
        for invalid in [[0, 0, 0], [1, -3, 1], [2, 0]]:
            with self.assertRaises(ValueError):
                sketch.add(invalid)
        sketch.add([2, 3, 4])
        self.assertEqual(list(sketch.weighted_rows()), [((F(1, 2), F(3, 4), F(1)), F(1))])
        with self.assertRaises(ValueError):
            sketch.add([1, 1, 1])


if __name__ == "__main__":
    unittest.main()

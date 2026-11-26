import math
import unittest
from fractions import Fraction as F

from pair_sketch import PairReturnSketch


class PairSketchTests(unittest.TestCase):
    def test_exact_moments_after_each_elimination(self):
        sketch = PairReturnSketch(3, 50, degree=4)
        ratios = []
        for j in range(30):
            s = F(51 + j, 100)
            ratios.append(s)
            sketch.add([2 * s, 0, 2])
            rows = list(sketch.weighted_pairs())
            self.assertLessEqual(len(rows), 5)
            self.assertTrue(all((i, k) == (2, 0) and mass > 0 for i, k, _, mass in rows))
            for exponent in range(5):
                self.assertEqual(sum(mass * r ** exponent for _, _, r, mass in rows),
                                 sum(r ** exponent for r in ratios))

    def test_tail_boundaries_duplicates_ties_and_extreme_ratios(self):
        sketch = PairReturnSketch(3, 100, degree=3, floor=F(1, 20))
        tail = [F(1, 10 ** 100), F(1, 10000), F(1, 1000),
                F(1, 600), F(1, 120), F(1, 100), F(1, 100)]
        ratios = tail + [F(1, 80), F(1, 32), F(1, 2), F(1), F(1)]
        for s in ratios:
            sketch.add([3, 3 * s, 0])
        sketch.add([0, 9, 0])
        sketch.add([0, 2, 7])
        rows = list(sketch.weighted_pairs())
        self.assertIn((1, None, F(0), F(1)), rows)
        self.assertIn((2, 1, F(2, 7), F(1)), rows)
        self.assertIn((0, 1, F(1), F(2)), rows)
        compressed_tail = [(s, m) for i, j, s, m in rows
                           if i == 0 and j == 1 and s < F(1, 80)]
        self.assertLessEqual(len(compressed_tail), 4)
        for k in range(4):
            self.assertEqual(sum(m * s ** k for s, m in compressed_tail),
                             sum(s ** k for s in tail))

    def test_oracle_after_compression(self):
        sketch = PairReturnSketch(3, 130, degree=8)
        rows = []
        for j in range(120):
            ratio = F(201 + (j * 7) % 190, 400)
            values = [F(0)] * 3
            i = j % 3
            values[i], values[(i+1) % 3] = F(1), ratio
            rows.append(values)
            sketch.add(values)
        self.assertLessEqual(sketch.retained_rows, 27)
        for w in [[0.80, 0.12, 0.08], [0.09, 0.15, 0.76], [0.33, 0.33, 0.34]]:
            loss, hessian = sketch.loss_hessian(w)
            direct = [sum(float(x) * p for x, p in zip(r, w)) for r in rows]
            self.assertAlmostEqual(loss, -sum(map(math.log, direct)), delta=1e-6)
            for i in range(3):
                for j in range(3):
                    direct_h = sum(float(r[i] * r[j]) / a ** 2 for r, a in zip(rows, direct))
                    self.assertAlmostEqual(hessian[i][j], direct_h, delta=2e-4)

    def test_input_and_default(self):
        sketch = PairReturnSketch(3, 1)
        self.assertGreater(sketch.degree, 2)
        for invalid in [[0, 0, 0], [1, 1, 1], [0, -1, 1], [1, 0]]:
            with self.assertRaises(ValueError):
                sketch.add(invalid)
        sketch.add([0, 1, 0])
        with self.assertRaises(ValueError):
            sketch.add([0, 0, 1])


if __name__ == "__main__":
    unittest.main()

import unittest
from decimal import Decimal as D

from engine import Costs, run_backtest
from research.mechanism import SIZES, first_strict_rank, scenarios, switch_terms, tables


class HurdleTests(unittest.TestCase):
    def test_modern_cost_breakdown(self):
        small = switch_terms(20_000)
        self.assertEqual(small["switch_cost_cny"], D("13.0395"))
        self.assertEqual(small["stamp_duty_cny"], D("0.9995"))
        self.assertEqual(small["transfer_fee_cny"], D("0.04"))
        self.assertEqual([switch_terms(s)["hurdle_bp"] for s in SIZES],
                         list(map(D, ("65.1975", "25.1975", "20.1975"))))

    def test_strict_boundary_and_zero_gradient(self):
        self.assertEqual(first_strict_rank(20, 5), 15)
        self.assertEqual(first_strict_rank("19.999999", 5), 14)
        self.assertEqual(first_strict_rank(20, 0), None)
        self.assertEqual(first_strict_rank(0, 0), None)
        self.assertEqual(first_strict_rank(0, 5), 11)
        with self.assertRaises(ValueError):
            first_strict_rank(20, -1)

    def test_grid_bounds_under_ledger(self):
        for size in SIZES:
            for scenario in scenarios():
                params = Costs(commission_bps=float(scenario.commission_bp),
                               minimum_commission=float(scenario.commission_floor_cny),
                               spread_bps=float(scenario.full_spread_bp))
                maximum = switch_terms(size, scenario)["max_one_lot_midpoint_cny"]
                for price, count in [(maximum, 1), (maximum + D(".01"), 0)]:
                    row = dict(date="2024-01-02", symbol="A", rank=1, can_buy=True,
                               can_sell=True, open=price, close=price)
                    result = run_backtest([row], size, costs=params)
                    self.assertEqual(len(result["trades"]), count, (price, size, scenario))

    def test_pairs_and_thresholds(self):
        hurdles, ranks = tables()
        self.assertEqual(len(hurdles), 21)
        self.assertEqual(len(ranks), 168)
        self.assertEqual(hurdles[0]["hurdle_minus_500k_same_scenario_bp"], 45)
        for row in ranks:
            if row["first_old_rank_to_sell"] is not None:
                self.assertLessEqual(row["net_gain_one_rank_earlier_bp"], 0)
                self.assertGreater(row["net_gain_at_first_rank_bp"], 0)


if __name__ == "__main__":
    unittest.main()

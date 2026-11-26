import unittest

from engine import prepare_panel
from research.robustness import annual_resets, etf_cash_comparisons, selected_ranks, years_panel


class ResetTests(unittest.TestCase):
    def test_reset_budgets_frozen_ties_and_reinvestment(self):
        rows = []
        for year in (2019, 2020, 2021):
            for month in range(1, 13):
                for asset in ("stock", "etf"):
                    rows.append(dict(date=f"{year}-{month:02d}-02", symbol=asset, asset_type=asset,
                                     rank=1, open=5, close=5, can_buy=True, can_sell=True,
                                     post_open_cash=0.1 if asset == "etf" else 0))
        panel = prepare_panel(rows)
        frozen = selected_ranks(years_panel(panel, [2019]))
        self.assertTrue(all(rank == 10 for rank in frozen.values()))
        results = annual_resets(panel, [2020, 2021], frozen)
        self.assertEqual(len(results), 6)
        self.assertTrue(all(row["selected_minus_rank10_pp"] == 0 for row in results))
        self.assertEqual(results[0]["rank10_terminal_nav"], results[3]["rank10_terminal_nav"])
        for row in etf_cash_comparisons(panel, [2020, 2021]):
            self.assertEqual(row["cash_orders"], 1)
            self.assertGreater(row["reinvest_orders"], 1)
            self.assertGreater(row["reinvest_distribution_cny"], row["cash_distribution_cny"])


if __name__ == "__main__":
    unittest.main()

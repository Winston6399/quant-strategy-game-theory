import unittest
from math import isclose

from engine import Costs, prepare_panel, run_backtest, stock_rates


def bar(day="2024-01-02", symbol="A", rank=1, price=8.0, **extra):
    return dict(date=day, symbol=symbol, rank=rank, open=price, close=price,
                can_buy=True, can_sell=True) | extra


def monthly_universe(day, symbols, **extra):
    return [bar(day, symbol, rank, **extra) for rank, symbol in enumerate(symbols, start=1)]


class LedgerTests(unittest.TestCase):
    def test_stamp_and_transfer_boundaries(self):
        self.assertEqual(stock_rates("2022-04-28"), (0.001, 0.00002))
        self.assertEqual(stock_rates("2022-04-29"), (0.001, 0.00001))
        self.assertEqual(stock_rates("2023-08-27"), (0.001, 0.00001))
        self.assertEqual(stock_rates("2023-08-28"), (0.0005, 0.00001))
        with self.assertRaises(ValueError):
            stock_rates("2015-07-31")

    def test_cash_and_drag_against_hand_ledger(self):
        # Slot = 2,000. New position = 200 * 8.004. Exit = 200 * 7.996.
        rows = [bar(), bar("2024-02-01", rank=None)]
        r = run_backtest(rows, 20000)
        self.assertEqual([t["shares"] for t in r["trades"]], [200, 200])
        self.assertEqual(r["trades"][0]["stamp_duty"], 0)
        self.assertAlmostEqual(r["trades"][1]["stamp_duty"], 1599.2 * 0.0005)
        expected = 20000 - 1.60 - 2 * 5 - 0.032 - 0.7996
        self.assertAlmostEqual(r["summary"]["terminal_nav"], expected)
        self.assertAlmostEqual(20000 - expected, r["summary"]["execution_cost"])
        self.assertAlmostEqual(r["path"][-1]["cash_weight"], 1)

    def test_rank_11_and_rank_20_retention(self):
        a = list("ABCDEFGHIJKLMNOPQRSTU")
        b = a[:9] + [a[10], a[9]] + a[11:]
        c = [s for s in a if s != "J"]
        c.insert(19, "J")
        d = c[:-2] + [c[-1], c[-2]]
        rows = sum((monthly_universe(day, order) for day, order in [
            ("2024-01-02", a), ("2024-02-01", b), ("2024-03-01", c), ("2024-04-01", d)]), [])
        panel = prepare_panel(rows)
        tight = run_backtest(panel, 100000, sell_rank=10)
        wide = run_backtest(panel, 100000, sell_rank=20)
        self.assertEqual([(t["date"], t["symbol"]) for t in tight["trades"] if t["side"] == "sell"],
                         [("2024-02-01", "J")])
        self.assertEqual([(t["date"], t["symbol"]) for t in wide["trades"] if t["side"] == "sell"],
                         [("2024-04-01", "J")])
        self.assertTrue(all(p["holdings"] == 10 for p in wide["path"]))

    def test_blocked_sale_occupies_slot(self):
        a = list("ABCDEFGHIJK")
        b = list("ABCDEFGHIKJ")
        rows = monthly_universe("2024-01-02", a) + monthly_universe("2024-02-01", b)
        rows[-1]["can_sell"] = False
        r = run_backtest(rows, 100000, sell_rank=10)
        self.assertEqual(len(r["trades"]), 10)
        self.assertEqual(r["path"][1]["blocked_sells"], 1)

    def test_cash_floor_and_lot_restrictions(self):
        # Even when a single lot at the midpoint exactly fits, charges must be funded.
        rows = [bar(price=20)]
        r = run_backtest(rows, 20000)
        self.assertEqual(r["summary"]["terminal_nav"], 20000)
        self.assertEqual(r["trades"], [])
        r = run_backtest(rows, 500000)
        self.assertGreater(r["trades"][0]["commission"], 5)
        self.assertEqual(r["trades"][0]["shares"] % 100, 0)

    def test_mandatory_exit_and_distributions(self):
        rows = [bar(), bar("2024-02-01", rank=None, price=4, close=0, can_sell=False,
                           open_share_factor=2, pre_open_cash=0.2, post_open_cash=0.1,
                           exit_cash=3)]
        r = run_backtest(rows, 20000)
        expected_cash = r["path"][0]["cash"] + 200 * 0.2 + 400 * 0.1 + 400 * 3
        self.assertAlmostEqual(r["summary"]["terminal_nav"], expected_cash)
        self.assertEqual(len(r["trades"]), 1)
        self.assertEqual(r["actions"][0]["shares"], 400)
        self.assertEqual(r["path"][1]["holdings"], 0)

    def test_absent_held_name_fails_and_future_corps_do_not_leak(self):
        initial_trades = run_backtest([bar()], 20000)["trades"]
        with self.assertRaisesRegex(ValueError, "missing held security"):
            run_backtest([bar(), bar("2024-02-01", symbol="B")], 20000)
        r = run_backtest([bar(post_open_cash=9, close=100), bar("2024-02-01", rank=11)], 20000)
        self.assertEqual(r["trades"], initial_trades)

    def test_etf_buy_hold_and_no_double_levies(self):
        rows = [bar(asset_type="etf"), bar("2024-02-01", asset_type="etf", post_open_cash=0.1)]
        r = run_backtest(rows, 20000, asset_type="etf")
        self.assertEqual(len(r["trades"]), 1)
        trade = r["trades"][0]
        self.assertEqual(trade["transfer_fee"] + trade["stamp_duty"], 0.0)
        self.assertEqual(trade["shares"], 2400)
        self.assertAlmostEqual(r["path"][1]["nav"] - r["path"][0]["nav"], 240)

    def test_no_rank_ties_or_duplicate_months(self):
        for rows in ([bar(), bar(symbol="B")], [bar(), bar("2024-03-01")],
                     [bar(), bar("2024-01-03")], [bar(), bar()]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                prepare_panel(rows)

    def test_etf_reinvestment_spends_only_known_cash(self):
        # The initial 2,400 units pay 0.12 each *after* the February order window.
        rows = [bar(asset_type="etf"), bar("2024-02-01", asset_type="etf", post_open_cash=0.12),
                bar("2024-03-01", asset_type="etf", can_buy=False),
                bar("2024-04-01", asset_type="etf")]
        for drip, count in [(True, 2), (False, 1)]:
            r = run_backtest(rows, 20000, asset_type="etf", etf_reinvest_cash=drip)
            self.assertEqual(len(r["trades"]), count)
            self.assertEqual(r["path"][1]["holdings"], 1)
            if drip:
                t = r["trades"][1]
                self.assertEqual((t["date"], t["shares"], t["commission"]), ("2024-04-01", 100, 5))
            for snapshot, path_row in zip(r["snapshots"], r["path"], strict=True):
                self.assertAlmostEqual(snapshot["weight"] + path_row["cash_weight"], 1)
                self.assertAlmostEqual(snapshot["market_value"] + path_row["cash"], path_row["nav"])

    def test_full_spread_is_half_per_side(self):
        costs = Costs(spread_bps=20, minimum_commission=0, commission_bps=0)
        r = run_backtest([bar()], 20000, costs=costs)
        t = r["trades"][0]
        self.assertTrue(isclose(t["price"] / t["reference_price"], 1.001))
        self.assertEqual(t["commission"], 0)

    def test_fractional_cash_in_lieu_uses_event_mark(self):
        # 249 opening shares; 0.5 bonus share is monetized at closing value.
        rows = [bar(lot_size=1, end_share_factor=1.5, post_open_cash=1, close=6),
                bar("2024-02-01", lot_size=1, open_share_factor=1.5, price=4, close=3)]
        with self.assertRaisesRegex(ValueError, "fractional entitlement"):
            run_backtest(rows, 20000)
        r = run_backtest(rows, 20000, fractional_entitlement="cash_in_lieu")
        self.assertEqual(r["trades"][0]["shares"], 249)
        self.assertEqual([p["fractional_cash"] for p in r["path"]], [3, 2])
        self.assertEqual([p["distribution_cash"] for p in r["path"]], [249, 0])
        self.assertEqual([s["shares"] for s in r["snapshots"]], [373, 559])


if __name__ == "__main__":
    unittest.main()

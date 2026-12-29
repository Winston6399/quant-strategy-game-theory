import unittest
from dataclasses import replace

from v2.engine import BASE, SCENARIOS, evaluate_switch, prepare_security


def security(symbol, **changes):
    row = dict(symbol=symbol, signal_date="2024-01-31", d1_date="2024-02-01",
               d2_date="2024-02-02", next_d1_date="2024-03-01", signal_close=10,
               d1_open=10, d1_close=10, d2_open=10, next_d1_open=10,
               d1_traded="1", d1_can_sell="1", d2_traded="1", d2_can_buy="1",
               d1_down_limit=9, d2_up_limit=11, pre_d1_factor=1, pre_d1_cash=0,
               d1_d2_factor=1, d1_d2_cash=0, d2_next_factor=1, d2_next_cash=0,
               delist_date="", exit_price="")
    return row | changes


class SwitchTests(unittest.TestCase):
    def test_self_financing_reconciles_flat_prices_and_both_costs(self):
        r = evaluate_switch(security("A"), security("B"), 20000)
        self.assertEqual(r["old_shares"], 200)
        self.assertEqual(r["ordered_shares"], 100)
        self.assertAlmostEqual(r["sell_cost"], 1 + 5 + 1999 * 0.00051)
        self.assertAlmostEqual(r["buy_cost"], 0.5 + 5 + 1000.5 * 0.00001)
        self.assertEqual(r["hold_terminal"], 2000)
        self.assertAlmostEqual(r["switch_terminal"], 2000 - r["execution_cost"])
        self.assertAlmostEqual(r["hold_advantage_bp"], r["execution_cost"] / 2000 * 10000)
        self.assertGreater(r["cash_left_after_buy"], 0)

    def test_sizing_uses_limit_not_d2_print_or_future_mark(self):
        old = security("A")
        sizes = []
        for opening, upper, last in [(7, 11, 500), (10, 11, 0.1), (10.3, 11, 6), (10, 9.99, 10)]:
            result = evaluate_switch(old, security("B", d2_open=opening, d2_up_limit=upper,
                                                    next_d1_open=last), 20000)
            sizes.append(result["ordered_shares"])
            self.assertEqual(result["buy_filled"], opening == 7 or (opening == 10 and upper == 11))
        self.assertEqual(sizes, [100]*4)

    def test_failed_buy_keeps_sale_cash_and_loses_upside(self):
        old = security("A", next_d1_open=20)
        r = evaluate_switch(old, security("B", d2_traded="0"), 20000, SCENARIOS["zero_cost"])
        self.assertTrue(r["sell_filled"] and r["buy_attempted"])
        self.assertFalse(r["buy_filled"])
        self.assertEqual((r["hold_terminal"], r["switch_terminal"]), (4000, 2000))
        self.assertEqual(r["hold_advantage_bp"], 10000)

    def test_halted_sell_forces_identical_with_income(self):
        old = security("A", d1_can_sell="0", d2_next_cash=0.5, next_d1_open=11)
        r = evaluate_switch(old, security("B"), 20000)
        self.assertFalse(r["buy_attempted"] or r["sell_filled"])
        self.assertEqual((r["hold_terminal"], r["switch_terminal"]), (2300, 2300))
        self.assertEqual(r["execution_cost"], 0)

    def test_preexisting_cash_entitlement_is_unavailable_for_order(self):
        old = security("A", pre_d1_cash=2, d1_open=8, d1_down_limit=7, d1_close=8,
                       d2_open=8, next_d1_open=8)
        new = security("B", d1_close=9, d2_open=9, next_d1_open=9)
        r = evaluate_switch(old, new, 20000, SCENARIOS["zero_cost"])
        # CNY 400 of accrued cash would otherwise finance a second 100-share lot.
        self.assertEqual(r["retained_receivable"], 400)
        self.assertEqual(r["ordered_shares"], 100)
        self.assertEqual(r["switch_terminal"], 2000)
        self.assertEqual(r["hold_terminal"], 2000)

    def test_ex_date_limit_adjustment_and_corporate_action_ownership(self):
        old = security("A", d1_d2_cash=1, d2_next_cash=2, next_d1_open=7)
        new = security("B", pre_d1_cash=2, d1_d2_cash=1, d1_d2_factor=2, d2_open=4.5,
                       d2_next_cash=0.5, d2_next_factor=2, next_d1_open=2)
        r = evaluate_switch(old, new, 20000, SCENARIOS["zero_cost"])
        self.assertAlmostEqual(r["buy_limit"], 4.59)
        self.assertEqual(r["ordered_shares"], 400)
        self.assertEqual(r["hold_receivable"], 600)
        self.assertEqual(r["retained_receivable"], 200)
        self.assertEqual((r["hold_terminal"], r["switch_terminal"]), (2000, 2000))

    def test_delisting_honors_recovery_and_pre_exit_income(self):
        old = security("A", d1_can_sell=0, delist_date="2024-02-02", exit_price=2,
                       d2_open=0, next_d1_open=0, d1_d2_cash=0.1)
        r = evaluate_switch(old, security("B"), 20000)
        self.assertEqual((r["hold_terminal"], r["switch_terminal"]), (420, 420))
        self.assertEqual((r["hold_terminal_cash"], r["hold_receivable"], r["hold_position_value"]), (400, 20, 0))
        r = evaluate_switch(security("A"), security("B", delist_date="2024-02-23",
                            exit_price=0, next_d1_open=0), 20000, SCENARIOS["zero_cost"])
        self.assertEqual((r["status"], r["switch_terminal"]), ("switched", 1000))

    def test_precise_limit_and_no_posthoc_lot_reduction(self):
        old = security("A")
        # Research spread debit makes fill exceed the investor's frozen price ceiling.
        new = security("B", d2_open=10.20, next_d1_open=15)
        base = evaluate_switch(old, new, 20000)
        self.assertEqual(base["status"], "buy_above_limit")
        self.assertEqual(base["buy_cost"], 0)
        self.assertEqual(base["execution_cost"], base["sell_cost"])
        for name in ("limit3", "limit5"):
            self.assertTrue(evaluate_switch(old, new, 20000, SCENARIOS[name])["buy_filled"])

    def test_lot_eligibility_and_brokerage_floor_sensitivity(self):
        a, b = prepare_security(security("A", signal_close=25)), prepare_security(security("B"))
        for name in ("base", "zero_cost", "no_minimum"):
            r = evaluate_switch(a, b, 20000, SCENARIOS[name])
            self.assertFalse(r["ownable"])
            self.assertIsNone(r["switch_advantage_bp"])
        unit = evaluate_switch(a, b, 20000, SCENARIOS["unit_lot"])
        no_floor = evaluate_switch(a, b, 20000, SCENARIOS["no_minimum_unit_lot"])
        self.assertEqual(unit["old_shares"], 80)
        self.assertLess(no_floor["sell_cost"], unit["sell_cost"])

    def test_fractional_entitlements_are_accounted_once(self):
        r = evaluate_switch(security("A", signal_close=13, pre_d1_factor=1.25),
                            security("B"), 20000, SCENARIOS["unit_lot"])
        # 153 old shares become 191 shares and 0.25*10 in cash in lieu.
        self.assertEqual(r["old_shares"], 153)
        self.assertEqual(r["hold_fractional_cash"], 2.5)
        self.assertEqual(r["switch_fractional_cash"], 2.5)
        self.assertEqual(r["hold_terminal"], 2000 - 153*13 + 191*10 + 2.5)

    def test_input_validation(self):
        with self.assertRaises(ValueError):
            evaluate_switch(security("A"), security("A"), 20000)
        with self.assertRaises(ValueError):
            evaluate_switch(security("A"), security("B", signal_date="2024-01-30"), 20000)
        with self.assertRaises(ValueError):
            evaluate_switch(security("A", next_d1_open=0), security("B"), 20000)
        with self.assertRaises(ValueError):
            replace(BASE, limit_premium=-0.1)


if __name__ == "__main__":
    unittest.main()

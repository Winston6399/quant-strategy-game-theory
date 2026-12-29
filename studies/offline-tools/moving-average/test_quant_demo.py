import tempfile
import unittest
from pathlib import Path
from datetime import date, timedelta
from quant_demo import Bar, Config, backtest, load_bars


def bars_from(prices):
    start = date(2024, 1, 1)
    return [Bar((start + timedelta(days=i)).isoformat(), float(p), float(p))
            for i, p in enumerate(prices)]


class BacktestTests(unittest.TestCase):
    def test_signal_fills_next_open(self):
        bars = bars_from([10, 11, 12, 20, 21])
        c = Config(fast=2, slow=3, lot=1, fee_rate=0, slippage=0)
        _, _, trades, decisions = backtest(bars, c)
        self.assertEqual(decisions[2]['action'], 'BUY')
        self.assertEqual(trades[0]['date'], bars[3].date)
        self.assertEqual(trades[0]['price'], 20)

    def test_future_does_not_change_past(self):
        bars = bars_from([10, 11, 12, 13, 14, 12, 9, 8, 20, 30])
        c = Config(fast=2, slow=3, lot=1)
        _, short_curve, _, short_decisions = backtest(bars[:7], c)
        _, full_curve, _, full_decisions = backtest(bars, c)
        self.assertEqual(short_curve, full_curve[:7])
        self.assertEqual(short_decisions, full_decisions[:7])

    def test_drawdown_latches_and_exits_next_open(self):
        bars = bars_from([10, 11, 12, 12, 3, 2, 20, 30, 40])
        c = Config(fast=2, slow=3, lot=1, target_weight=0.8,
                   fee_rate=0, slippage=0, halt_drawdown=0.1)
        summary, curve, trades, _ = backtest(bars, c)
        self.assertTrue(summary['halted'])
        self.assertTrue(all(r['halted'] for r in curve[4:]))
        exits = [t for t in trades if t['reason'] == 'drawdown_halt']
        self.assertEqual(exits[0]['date'], bars[5].date)
        self.assertGreater(summary['max_close_drawdown'], 0.1)
        self.assertEqual(len([t for t in trades if t['side'] == 'BUY']), 1)

    def test_insufficient_budget_never_borrows(self):
        c = Config(initial_cash=100, fast=2, slow=3, lot=100)
        _, curve, trades, _ = backtest(bars_from([10, 11, 12, 13, 14]), c)
        self.assertEqual(trades, [])
        self.assertTrue(all(r['cash'] >= 0 and r['qty'] == 0 for r in curve))

    def test_bad_csv_rejected(self):
        with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as directory:
            p = Path(directory) / 'bad.csv'
            for body in [
                '2024-01-01,10,nan\n',
                '2024-01-01,10,10\n2024-01-01,11,11\n',
                '2024-01-02,10,10\n2024-01-01,11,11\n',
                '2024-01-01,-1,10\n',
            ]:
                p.write_text('date,open,close\n' + body, encoding='utf-8')
                with self.assertRaises(ValueError):
                    load_bars(p)


if __name__ == '__main__':
    unittest.main()

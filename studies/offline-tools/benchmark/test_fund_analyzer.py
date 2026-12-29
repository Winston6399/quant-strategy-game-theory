import tempfile
import unittest
from pathlib import Path
from fund_analyzer import analyze, drawdown_details, load_rows


class AnalyzerTests(unittest.TestCase):
    def test_known_compounding(self):
        rows = [dict(date=d, fund=f, benchmark=b) for d, f, b in [
            ('2024-01-01', 100, 100), ('2024-02-01', 110, 105),
            ('2024-03-01', 99, 99.75)]]
        s, _, _ = analyze(rows)
        self.assertAlmostEqual(s['fund_total_return'], -.01)
        self.assertAlmostEqual(s['arithmetic_active_total_return'], -.0075)
        self.assertAlmostEqual(s['geometric_relative_total_return'], 99 / 99.75 - 1)
        self.assertIsNone(s['fund_calendar_cagr'])

    def test_drawdown_recovery(self):
        dates = ['2024-01-01', '2024-02-01', '2024-03-01', '2024-04-01']
        d = drawdown_details(dates, [100, 120, 90, 120])
        self.assertAlmostEqual(d['max_drawdown'], .25)
        self.assertEqual(d['peak_date'], dates[1])
        self.assertEqual(d['trough_date'], dates[2])
        self.assertEqual(d['recovery_date'], dates[3])
        self.assertFalse(d['recovery_is_censored'])

    def test_unrecovered_drawdown(self):
        dates = ['2024-01-01', '2024-02-01', '2024-03-01']
        d = drawdown_details(dates, [100, 80, 90])
        self.assertTrue(d['recovery_is_censored'])
        self.assertIsNone(d['recovery_date'])

    def test_identical_series_have_zero_active_risk(self):
        rows = [dict(date=f'{2023 + i // 12}-{i % 12 + 1:02d}-01',
                     fund=100 + i, benchmark=100 + i) for i in range(14)]
        s, _, rolling = analyze(rows)
        self.assertEqual(s['annualized_tracking_error'], 0)
        self.assertIsNone(s['annualized_information_ratio'])
        self.assertEqual(s['active_tie_count'], 13)
        self.assertEqual(s['relative_drawdown']['max_drawdown'], 0)
        self.assertEqual(len(rolling), 2)

    def test_scaling_does_not_change_returns(self):
        rows = [dict(date=d, fund=f, benchmark=b) for d, f, b in [
            ('2024-01-01', 1, 1000), ('2024-02-01', 1.1, 1050),
            ('2024-03-01', 1.05, 1030)]]
        scaled = [dict(date=r['date'], fund=r['fund'] * 7, benchmark=r['benchmark'] * 3) for r in rows]
        s, _, _ = analyze(rows)
        t, _, _ = analyze(scaled)
        for key in ('fund_total_return', 'benchmark_total_return', 'geometric_relative_total_return'):
            self.assertAlmostEqual(s[key], t[key])

    def test_invalid_input_rejected(self):
        with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp:
            path = Path(tmp) / 'bad.csv'
            for body in ['2024-01-01,nan,1\n',
                         '2024-01-01,0,1\n',
                         '2024-01-01,1,1\n2024-01-01,1,1\n']:
                path.write_text('date,fund_total_return,benchmark_total_return\n' + body, encoding='utf-8')
                with self.assertRaises(ValueError):
                    load_rows(path)


if __name__ == '__main__':
    unittest.main()

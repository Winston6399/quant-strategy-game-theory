from types import SimpleNamespace
import unittest

from analyze import choose_years, interval, pair_observations
from engine import prepare_panel


class AnalysisTests(unittest.TestCase):
    def test_calendar_split_drops_partial_end_year(self):
        dates = [SimpleNamespace(day=f"{year}-{month:02d}-03") for year in range(2018, 2023)
                 for month in range(1, 13)]
        self.assertEqual(choose_years(dates, dates[:-1]), {"train": [2018, 2019], "test": [2020, 2021]})

    def test_only_incumbent_owns_first_day_distribution(self):
        rows = []
        for day, ranks in [("2020-01-02", [10, 11]), ("2020-02-03", [11, 10])]:
            for symbol, rank in zip(("A", "B"), ranks):
                rows.append(dict(date=day, symbol=symbol, rank=rank, open=10, close=10,
                                 can_buy=1, can_sell=1, pre_open_cash=1, post_open_cash=int(symbol == "B")))
        values = pair_observations(prepare_panel(rows).by_type["stock"])
        self.assertEqual([r["exact_10_to_11"] for r in values], [0, 1])
        self.assertAlmostEqual(values[1]["advantage_bp"], 1000)

    def test_interval_handles_missing_months_without_compressing_calendar(self):
        self.assertEqual(interval([3., None, 3.] * 8, repetitions=100), (3., 3.))
        self.assertEqual(interval([3., None] * 5), ("", ""))

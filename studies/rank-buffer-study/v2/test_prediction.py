"""Independent checks of the forecast and estimands in the frozen v2 study."""

import json
import tempfile
import unittest
from pathlib import Path

import numpy as np
import pandas as pd

from v2 import predict, study


def feature_row(value=0.0):
    return dict.fromkeys(predict.FEATURES, value)


class ForecastTimingTests(unittest.TestCase):
    def test_signal_features_have_no_dependency_on_execution_or_labels(self):
        # Providing only information at formation makes any extra lookup fail.
        old = dict(signal_close=10., rank300=11, earnings_yield=.12, signal_date="2024-01-31")
        new = dict(signal_close=30., rank300=9, earnings_yield=.13)
        small = predict.signal_features(old, new, "rank300", 20_000)
        self.assertEqual(small["projected_unaffordable"], 1)
        self.assertEqual(small["old_lot_share"], .5)
        self.assertEqual(small["new_lot_share"], 1.5)
        # One sale of 200 shares, no buy. Statutory rates as of the signal date.
        sold = 2000 * (1 - .0005)
        expected_charge = (2000 - sold) + 5 + sold * (.0005 + .00001)
        self.assertAlmostEqual(small["offset_bp"], expected_charge / 2000 * 10_000)
        for key in ("d1_open", "d1_close", "d2_open", "next_d1_open", "hold_advantage_bp",
                    "buy_filled", "pre_d1_cash", "d1_d2_factor", "d2_next_cash"):
            old[key], new[key] = object(), object()
        self.assertEqual(predict.signal_features(old, new, "rank300", 20_000), small)

    def test_hierarchical_weights_and_regularized_normal_equations(self):
        # Date A has two pairs with respectively 1 and 3 ownable budgets. B has one.
        rows = []
        for date, pair, cap, x, y in [
            ("A", "x", 20, 1, 6), ("A", "z", 20, 2, 15), ("A", "z", 100, 3, 18),
            ("A", "z", 500, 5, 24), ("B", "y", 500, 8, 33),
        ]:
            fields = dict(feature_row(), ey_gap=x, offset_bp=6.)
            rows.append(dict(fields, date=date, pair=pair, capital=cap, hold_advantage_bp=y))
        frame = pd.DataFrame(rows)
        fitted = predict.fit(frame)
        w = np.array([1/4, 1/12, 1/12, 1/12, 1/2])
        x, y = frame.ey_gap.to_numpy(), frame.hold_advantage_bp.to_numpy() - 6
        avg, intercept = sum(w*x), sum(w*y)
        sd = sum(w*(x-avg)**2)**.5
        z = (x-avg)/sd
        slope = sum(w*z*(y-intercept)) / (sum(w*z*z) + .1)
        self.assertAlmostEqual(fitted.intercept, intercept)
        self.assertAlmostEqual(fitted.sd[0], sd)
        self.assertAlmostEqual(fitted.coefficients[0], slope)
        np.testing.assert_allclose(fitted.coefficients[1:], 0., atol=1e-10)
        future = frame.copy()
        future["ey_gap"] = [1e9, -1e9, 4., 4., 4.]
        future["hold_advantage_bp"] = np.nan
        future["buy_filled"] = False
        expected = 6 + intercept + slope * (np.array([8., 1., 4., 4., 4.]) - avg) / sd
        np.testing.assert_allclose(fitted.predict(future), expected)

    def test_pairing_uses_nearest_ranked_newcomers_without_replacement(self):
        first = list("ABCDEFGHIJKLMNO")
        # C and A are the qualifying exits in current-rank order. B falls to 21.
        second = list("DEKFGHLIMJ") + ["C", "A"] + list("NPQRSTUV") + ["B"]
        rows = []
        for day, names in (("2020-01-02", first), ("2020-02-03", second)):
            for rank, symbol in enumerate(names, 1):
                rows.append(dict(symbol=symbol, rank300=str(rank), rank500=str(rank),
                                 d1_date=day, next_d1_open=1000-rank))
        panel = pd.DataFrame(rows).sample(frac=1., random_state=3)
        result = [(pool, o["symbol"], n["symbol"]) for pool, o, n in study.pairs(panel)]
        self.assertEqual(result, [(pool, o, n) for pool in ("300","500")
                                  for o, n in [("C","K"), ("A","L")]])


def observation(pool, date, pair, cap, lot_share, offset, value):
    # A constant training residual makes the direction known without using v2.fit.
    return dict(feature_row(), pool=pool, date=date, pair=pair, capital=cap,
                old="old"+pair, new="new"+pair, scenario="base", ownable=True,
                new_lot_share=lot_share, projected_unaffordable=0, offset_bp=offset,
                next_d1=(pd.Period(date, "M")+1).start_time.date().isoformat(),
                hold_advantage_bp=value, buy_filled=True, sell_filled=True, status="switched",
                cash_left_after_buy=0., initial_slot=cap/10, execution_cost=1.)


def synthetic_decisions():
    rows = []
    for j, fraction in enumerate([.10, .20, .30, .40, .50, .60]):
        date = "2019-" + f"{j+1:02}"
        for cap in (20_000,500_000):
            rows.append(observation("300", date, str(j), cap, fraction, 30., 20.))
    # This label reaches the cutoff exactly and must be excluded.
    for cap in (20_000,500_000):
        rows.append(observation("300", "2020-12", "cutoff", cap, 99., 1., 1e12))
    # Some months have three pairs, some have one and every fourth month has none.
    configurations = [
        [("x", .10, 20., 10.), ("y", .10, 20., 30.), ("z", .60, 0., -40.)],
        [("w", .60, 20., 80.)], [("p", .10, 0., -10.)], [],
    ]
    for j, date in enumerate(study.TEST_DATES):
        for pair, lot_share, offset, value in configurations[j%4]:
            for cap in (20_000,500_000):
                rows.append(observation("500", date, pair, cap, lot_share, offset,
                                        value if cap == 20_000 else 0.))
    return pd.DataFrame(rows)


class EstimandTests(unittest.TestCase):
    def test_primary_policy_and_mechanism_use_their_prespecified_denominators(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            study.analyze(synthetic_decisions(), out)
            model = json.loads((out / "model.json").read_text())
            self.assertEqual(model["training_unique_events"], 6)
            self.assertEqual(model["training_last_exit"], "2019-07-01")
            self.assertAlmostEqual(model["intercept"], -10.)
            np.testing.assert_allclose(model["coefficients"], 0., atol=1e-10)
            policy = pd.read_csv(out / "policy_value.csv")
            primary = policy.query("pool == 500 and capital == 20000 and subset == 'all' and block == 6")
            points = primary.set_index("reference").point_bp
            np.testing.assert_allclose(points["switch"], ((10+30)/3 + 80 + 0 + 0)/4)
            np.testing.assert_allclose(points["hold"], (40/3 + 0 + 10 + 0)/4)
            calendar = pd.read_csv(out / "calendar_value.csv").query(
                "pool==500 and capital==20000 and reference=='hold'")
            np.testing.assert_allclose(calendar.gain_bp, np.tile([40/3, 0., 10., 0.], 15))

            # High group contributes -40 in month A and +80 in B. Low contributes
            # +20 in A and -10 in C. Empty group-months have no denominator.
            report = pd.read_csv(out / "mechanism_contrasts.csv")
            result = report.query("pool == 500 and scenario == 'base' and block == 6").iloc[0]
            expected_mechanism = (-40+80)/2 - (20-10)/2
            self.assertAlmostEqual(result.high_minus_low_bp, expected_mechanism)
            self.assertEqual(result.valid_draws, 4000)
            # Independent circular-block construction; both groups share each
            # resampled date, with their represented-month counts recalculated.
            rng = np.random.default_rng(20721)
            starts = rng.integers(60, size=(4000,10))
            high = np.tile([-40., 80., np.nan, np.nan], 15)
            low = np.tile([20., np.nan, -10., np.nan], 15)
            diffs = []
            for initial in starts:
                ix = [int((s+k) % 60) for s in initial for k in range(6)]
                diffs.append(np.nanmean(high[ix]) - np.nanmean(low[ix]))
            np.testing.assert_allclose([result.low_bp, result.high_bp],
                                       np.quantile(diffs, [.025, .975]))


if __name__ == "__main__":
    unittest.main()

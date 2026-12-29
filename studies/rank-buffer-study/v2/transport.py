"""Apply the locked model to another historical universe without fitting parameters."""
import json
from pathlib import Path

import numpy as np
import pandas as pd

from v2.engine import BASE
from v2.predict import Forecast
from v2.study import TEST_DATES, blocks, calendar_series, decisions, estimate

ROOT = Path(__file__).resolve().parent


def read_model(out):
    settings = json.loads((out/"model.json").read_text(encoding="utf8"))
    return Forecast(**{key:settings[key] for key in Forecast.__dataclass_fields__})


def run_extension(panel_path, out):
    archived = pd.read_csv(out/"decision_ledgers.csv.gz")
    train = archived.loc[(archived.pool==300) & archived.scenario.eq("base") & archived.ownable &
                         (archived.next_d1 < "2021-01-01")]
    primary = archived.loc[(archived.pool==500) & archived.scenario.eq("base") & archived.ownable &
                           archived.date.isin(TEST_DATES)]
    panel = pd.read_csv(panel_path,dtype=str,keep_default_na=False)
    events = decisions(panel, ("1000",), {"base":BASE})
    test = events.loc[events.ownable & events.date.isin(TEST_DATES)].copy()
    test["forecast_bp"] = read_model(out).predict(test)
    test["hold"] = test.forecast_bp > 0
    test["vs_hold"] = np.where(test.hold, 0., -test.hold_advantage_bp)
    test["vs_switch"] = np.where(test.hold, test.hold_advantage_bp, 0.)
    stats = []
    for cap, f in test.groupby("capital"):
        train_cap = train.loc[train.capital.eq(cap)]
        primary_cap = primary.loc[primary.capital.eq(cap)]
        tnames = set(train_cap.old) | set(train_cap.new)
        pnames = set(primary_cap.old) | set(primary_cap.new)
        f = f.copy()
        predicted_cash = f.residual_gap + f.initial_cash/f.initial_slot
        actual_cash = f.cash_left_after_buy / f.initial_slot
        cash_center = (train_cap.cash_left_after_buy/train_cap.initial_slot).groupby(train_cap.date).mean().mean()
        f["cash_gain"] = 100*(abs(actual_cash-cash_center) - abs(predicted_cash-actual_cash))
        stats_row = dict(capital=cap, raw_pairs=len(events.loc[events.capital.eq(cap)&events.date.isin(TEST_DATES)]),
                         events=len(f), months=f.date.nunique(), predicted_holds=f.hold.sum(),
                         no_training_names=(~f.old.isin(tnames) & ~f.new.isin(tnames)).sum(),
                         no_primary_names=(~f.old.isin(pnames) & ~f.new.isin(pnames)).sum(),
                         actual_cash_pct=100*actual_cash.mean(),cash_mae_pp=100*abs(predicted_cash-actual_cash).mean(),
                         buy_filled=f.buy_filled.sum(),model_accuracy=(f.hold==(f.hold_advantage_bp>0)).mean())
        for col in ("vs_hold","vs_switch","cash_gain"):
            zero = np.nan if col=="cash_gain" else 0.
            for suffix,val in zip(("","_lo","_hi"),estimate(calendar_series(f,col,zero),blocks(6))):
                stats_row[col+suffix]=val
        stats.append(stats_row)
    test.to_csv(out/"transport_events.csv",index=False)
    pd.DataFrame(stats).to_csv(out/"transport_summary.csv",index=False)


if __name__ == "__main__":
    run_extension(ROOT/"data/extension1000/panel.csv.gz", ROOT/"results")

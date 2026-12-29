"""Post-readout diagnostics. The target policy and its frozen tests are unchanged."""
from pathlib import Path

import numpy as np
import pandas as pd

from v2.study import TEST_DATES, blocks, calendar_series, estimate


ROOT = Path(__file__).resolve().parent
KEY = ["date", "pair"]


def decomposition(rows, panel):
    """Measure the two financed stock gains and ticket costs independently of policy scores."""
    px = panel.set_index(["signal_date", "symbol"])
    old = px.loc[list(zip(rows.signal_date, rows.old))].reset_index(drop=True)
    new = px.loc[list(zip(rows.signal_date, rows.new))].reset_index(drop=True)
    f = rows.reset_index(drop=True).copy()
    pre = f.old_shares * old.pre_d1_factor
    nearest = pre.round()
    sold = np.where(abs(pre-nearest) <= 1e-8, nearest, np.floor(pre))
    common_income = f.old_shares * old.pre_d1_cash + np.maximum(0, pre-sold)*old.d1_open
    old_value = sold * old.d1_open
    new_value = np.where(f.buy_filled, f.ordered_shares * new.d2_open, 0.)
    scale = 10000 / f.initial_slot
    f["old_gain_bp"] = np.where(f.sell_filled, scale*(f.hold_terminal - f.initial_cash - common_income - old_value), 0.)
    f["minus_new_gain_bp"] = np.where(f.sell_filled, -scale*(f.switch_terminal - f.cash_left_after_buy - common_income - new_value), 0.)
    f["cost_bp"] = scale * f.execution_cost
    reconstructed = f.old_gain_bp + f.minus_new_gain_bp + f.cost_bp
    if not np.allclose(reconstructed, f.hold_advantage_bp, atol=1e-6, rtol=0):
        raise ValueError("Stock gains and ticket costs do not reconcile to terminal wealth")
    return f


def summarize(panel_path, out):
    ledger = pd.read_csv(out/"decision_ledgers.csv.gz")
    panel = pd.read_csv(panel_path, usecols=["signal_date","symbol","pre_d1_factor","pre_d1_cash","d1_open","d2_open"])
    ledger = ledger.loc[ledger.ownable].copy()
    ledger["predicted_cash"] = ledger.residual_gap + ledger.initial_cash/ledger.initial_slot
    ledger["real_cash"] = ledger.cash_left_after_buy/ledger.initial_slot
    training = ledger.loc[(ledger.pool == 300) & (ledger.scenario == "base") & (ledger.next_d1 < "2021-01-01")]
    test = ledger.loc[(ledger.pool == 500) & ledger.date.isin(TEST_DATES)]
    stats, friction, parts = [], [], []
    idx = blocks(6)
    base = test.loc[test.scenario.eq("base")]
    for capital, sample in base.groupby("capital"):
        f = sample.copy()
        benchmark = training.loc[training.capital.eq(capital)].groupby("date").real_cash.mean().mean()
        f["cash_error"] = abs(f.predicted_cash - f.real_cash)
        f["mae_saving"] = abs(benchmark - f.real_cash) - f.cash_error
        improvement = estimate(calendar_series(f, "mae_saving", np.nan), idx)
        stats.append(dict(capital=capital, events=len(f), mean_real_pct=100*f.real_cash.mean(),
                          mean_prediction_pct=100*f.predicted_cash.mean(), mae_pp=100*f.cash_error.mean(),
                          benchmark_pct=100*benchmark, mae_saving_pp=100*improvement[0],
                          low_pp=100*improvement[1], high_pp=100*improvement[2],
                          projected_no_lot=f.projected_unaffordable.sum(),
                          buy_not_filled=(~f.buy_filled).sum(),
                          correct_nonfills=(f.projected_unaffordable.eq(1) & ~f.buy_filled).sum()))
    base = decomposition(base, panel)
    small = base.loc[base.capital.eq(20000)].set_index(KEY)
    large = base.loc[base.capital.eq(500000)].set_index(KEY).loc[small.index]
    terms = ["old_gain_bp", "minus_new_gain_bp", "cost_bp", "hold_advantage_bp"]
    diff = (small[terms] - large[terms]).reset_index()
    for term in terms:
        point,lo,hi = estimate(calendar_series(diff,term,np.nan), idx)
        parts.append(dict(term=term,mean_bp=point,low_bp=lo,high_bp=hi,events=len(diff)))
    common = small.index
    for scenario, group in test.groupby("scenario"):
        pivot = group.pivot(index=KEY,columns="capital",values="hold_advantage_bp").loc[common]
        gap = pivot[20000]-pivot[500000]
        ref = diff.set_index(KEY).hold_advantage_bp
        compare = pd.DataFrame(dict(abs_gap=abs(gap), reduction_vs_base=abs(ref) - abs(gap))).reset_index()
        stat = estimate(calendar_series(compare, "reduction_vs_base", np.nan),idx)
        friction.append(dict(scenario=scenario, events=len(gap),
                             mean_abs_bp=np.nanmean(calendar_series(compare,"abs_gap",np.nan)),
                             reduction_bp=stat[0],low_bp=stat[1],high_bp=stat[2]))
    for name, records in [("cash_forecast",stats),("paired_attribution",parts),("size_dispersion",friction)]:
        pd.DataFrame(records).to_csv(out/(name+".csv"),index=False)


if __name__ == "__main__":
    summarize(ROOT/"data/generated/panel.csv.gz", ROOT/"results")

"""Additional data-quality and short-calendar checks, without re-estimation."""
from pathlib import Path

import numpy as np
import pandas as pd

from v2.engine import BASE
from v2.study import blocks, calendar_series, decisions, estimate
from v2.transport import read_model

ROOT = Path(__file__).resolve().parent


def exact_crossings(primary, extension, out):
    rows = []
    for pool,panel_file,event_file in [(500,primary,"forecast_events.csv"),(1000,extension,"transport_events.csv")]:
        field = "rank"+str(pool)
        panel = pd.read_csv(panel_file,usecols=["d1_date","symbol",field])
        panel["month"] = pd.PeriodIndex(panel.d1_date,freq="M")+1
        previous = panel.set_index(["month","symbol"])[field]
        events = pd.read_csv(out/event_file)
        for capital,group in events.loc[events.pool.eq(pool)].groupby("capital"):
            near = group.loc[group.old_rank.eq(11) & group.new_rank.eq(10)]
            prior = [previous.get((pd.Period(d,"M"),old)) for d,old in zip(near.date,near.old)]
            new_prior = [previous.get((pd.Period(d,"M"),new)) for d,new in zip(near.date,near.new)]
            rows.append(dict(pool=pool,capital=capital,eligible_pairs=len(group),current_11_vs_10=len(near),
                             incumbent_10_to_11=sum(p==10 for p in prior),
                             exact_swap=sum(p==10 and n==11 for p,n in zip(prior,new_prior))))
    pd.DataFrame(rows).to_csv(out/"exact_rank_crossings.csv",index=False)


def exclude_corrections(flags_path, out):
    f = pd.read_csv(out/"forecast_events.csv")
    flags = pd.read_csv(flags_path)
    keys = ["pool","capital","signal_date","old","new"]
    exclude = flags.loc[flags.flag_kind.eq("verified_cash_correction"),keys].drop_duplicates()
    joined = f.loc[f.pool.eq(500)].merge(exclude, on=keys, how="left", indicator=True, validate="one_to_one")
    rows = []
    for cap, group in joined.groupby("capital"):
        clean = group.loc[group._merge.eq("left_only")]
        for action in ("hold","switch"):
            point,lo,hi = estimate(calendar_series(clean,"gain_vs_"+action),blocks(6))
            rows.append(dict(capital=cap, reference=action, events=len(clean), removed=len(group)-len(clean),
                             point_bp=point,low_bp=lo,high_bp=hi))
    pd.DataFrame(rows).to_csv(out/"corporate_action_sensitivity.csv",index=False)


def later_calendar(panel_path, out):
    dates = pd.period_range("2026-01","2026-08",freq="M").astype(str)
    panel = pd.read_csv(panel_path,dtype=str,keep_default_na=False)
    all_pairs = decisions(panel,("300","500","1000"),{"base":BASE})
    test = all_pairs.loc[all_pairs.date.isin(dates) & all_pairs.ownable].copy()
    test["hold"] = read_model(out).predict(test) > 0
    test["vs_hold"] = np.where(test.hold, 0., -test.hold_advantage_bp)
    test["vs_switch"] = np.where(test.hold,test.hold_advantage_bp,0.)
    predicted_cash = test.residual_gap + test.initial_cash/test.initial_slot
    test["cash_error_pp"] = 100*abs(predicted_cash-test.cash_left_after_buy/test.initial_slot)
    summaries, months = [], []
    for pool in ("300","500","1000"):
        for cap in (20000,100000,500000):
            f = test.loc[test.pool.eq(pool) & test.capital.eq(cap)]
            idx = f.groupby("date").agg(vs_hold=("vs_hold","mean"),vs_switch=("vs_switch","mean"),
                                        events=("pair","count")).reindex(dates,fill_value=0)
            row = dict(pool=pool,capital=cap,events=len(f),months=f.date.nunique(),holds=int(f.hold.sum()),
                       filled=int(f.buy_filled.sum()),cash_mae_pp=f.cash_error_pp.mean())
            for ref in ("vs_hold","vs_switch"):
                leave_one_out=(idx[ref].sum()-idx[ref])/(len(idx)-1)
                row.update({ref:idx[ref].mean(),ref+"_loo_low":leave_one_out.min(),ref+"_loo_high":leave_one_out.max()})
            summaries.append(row)
            months.extend(dict(pool=pool,capital=cap,date=d,**rec) for d,rec in idx.to_dict("index").items())
    pd.DataFrame(months).to_csv(out/"later_calendar_months.csv",index=False)
    pd.DataFrame(summaries).to_csv(out/"later_calendar_summary.csv",index=False)


if __name__ == "__main__":
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,default=ROOT/"results")
    p.add_argument("--flags",type=Path,default=ROOT/"data/generated/pair_action_flags.csv")
    p.add_argument("--primary",type=Path,default=ROOT/"data/generated/panel.csv.gz")
    p.add_argument("--extension",type=Path,default=ROOT/"data/extension1000/panel.csv.gz")
    p.add_argument("--later-panel",type=Path)
    args = p.parse_args()
    exclude_corrections(args.flags,args.out)
    exact_crossings(args.primary,args.extension,args.out)
    if args.later_panel:
        later_calendar(args.later_panel,args.out)

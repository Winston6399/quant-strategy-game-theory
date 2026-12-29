"""Frozen validation on CSI 500. Run from the replication root as python -m v2.study."""
import argparse
import csv
import gzip
import hashlib
import json
from pathlib import Path

import numpy as np
import pandas as pd

from v2.engine import SCENARIOS, evaluate_switch, prepare_security
from v2.predict import FEATURES, fit, signal_features

ROOT = Path(__file__).resolve().parent
CAPITALS = (20_000, 100_000, 500_000)
TEST_DATES = pd.period_range("2021-01", "2025-12", freq="M").astype(str).tolist()


def pairs(panel, pools=("300", "500")):
    """Generate pairs without looking at execution, terminal returns or capital."""
    for pool in pools:
        field = "rank" + pool
        ranked = panel.loc[panel[field].ne("")].copy()
        ranked[field] = ranked[field].astype(float).astype(int)
        last = None
        for _, month in ranked.groupby("d1_date", sort=True):
            month = month.sort_values([field, "symbol"])
            top = month.loc[month[field].le(10)]
            assert len(top) == 10 and top.symbol.is_unique
            if last is not None:
                outgoing = month.loc[month[field].between(11, 20) & month.symbol.isin(last)]
                newcomers = top.loc[~top.symbol.isin(last)]
                yield from ((pool, old, new) for old, new in
                            zip(outgoing.to_dict("records"), newcomers.to_dict("records")))
            last = set(top.symbol)


def decisions(panel, pools=("300", "500"), scenarios=SCENARIOS):
    rows = []
    for pool, old, new in pairs(panel, pools):
        day = old["d1_date"]
        old_bar, new_bar = prepare_security(old), prepare_security(new)
        for capital in CAPITALS:
            features = signal_features(old, new, "rank"+pool, capital)
            for scen, assumptions in scenarios.items():
                ledger = evaluate_switch(old_bar, new_bar, capital, assumptions)
                rows.append(dict(pool=pool, date=day[:7], signal_date=old["signal_date"],
                                 next_d1=old["next_d1_date"], old=old["symbol"], new=new["symbol"],
                                 pair=old["symbol"]+"/"+new["symbol"], capital=capital, scenario=scen,
                                 old_rank=old["rank"+pool], new_rank=new["rank"+pool], **features, **ledger))
    return pd.DataFrame(rows)


def blocks(length, n=60):
    rng = np.random.default_rng(20721)
    starts = rng.integers(0, n, size=(4000, (n+length-1)//length))
    return ((starts[:,:,None] + np.arange(length)) % n).reshape(4000, -1)[:, :n]


def calendar_series(frame, column, missing=0.):
    return frame.groupby("date")[column].mean().reindex(TEST_DATES, fill_value=missing).to_numpy(float)


def estimate(values, idx):
    draws = np.nanmean(values[idx], axis=1)
    return [np.nanmean(values), *np.nanquantile(draws, [.025, .975])]


def cut_scores(values, cuts):
    return np.select([values <= cuts[0], values > cuts[1]], ["low", "high"], default="middle")


def analyze(events, out):
    base = events.loc[events.scenario.eq("base") & events.ownable].copy()
    train = base.loc[base.pool.eq("300") & base.next_d1.lt("2021-01-01")].copy()
    model = fit(train)
    train["forecast_bp"] = model.predict(train)
    test = base.loc[base.date.isin(TEST_DATES)].copy()
    test["forecast_bp"] = model.predict(test)
    test["hold"] = test.forecast_bp.gt(0)
    y = test.hold_advantage_bp
    test["gain_vs_switch"] = np.where(test.hold, y, 0.)
    test["gain_vs_hold"] = np.where(test.hold, 0., -y)
    test["gain_vs_guard"] = (test.hold.astype(int)-test.projected_unaffordable)*y
    training_names = set(train.old) | set(train.new)
    test["unseen_pair_names"] = ~test.old.isin(training_names) & ~test.new.isin(training_names)
    test.to_csv(out/"forecast_events.csv", index=False)
    model_dict = model.export()
    model_dict["training_last_exit"] = train.next_d1.max()
    model_dict["training_unique_events"] = len(train.drop_duplicates(["date","pair"]))
    calendar_pred, scores, calibration, policies, counts = [], [], [], [], []
    for (pool, cap), f in test.groupby(["pool","capital"]):
        tr = train.loc[train.capital.eq(cap)]
        tr_mean = tr.groupby("date").hold_advantage_bp.mean().mean()
        fixed = "hold" if tr_mean > 0 else "switch"
        calibration_cuts = tr.forecast_bp.quantile([1/3,2/3]).to_numpy()
        f = f.copy()
        f["calibration_group"] = cut_scores(f.forecast_bp, calibration_cuts)
        for g, part in f.groupby("calibration_group"):
            calibration.append(dict(pool=pool, capital=cap, group=g, events=len(part),
                                    mean_forecast_bp=part.forecast_bp.mean(), mean_actual_bp=part.hold_advantage_bp.mean()))
        for name, part in [("all",f),("train_unseen_names",f.loc[f.unseen_pair_names]),
                           ("anticipated_affordable",f.loc[f.projected_unaffordable.eq(0)])]:
            if part.empty:
                continue
            yy = part.hold_advantage_bp
            scores.append(dict(pool=pool, capital=cap, subset=name, events=len(part),
                               represented_months=part.date.nunique(), hold_fraction=part.hold.mean(),
                               mae_bp=np.mean(abs(yy-part.forecast_bp)), mse_bp2=np.mean((yy-part.forecast_bp)**2),
                               mse_training_mean_bp2=np.mean((yy-tr_mean)**2), mean_train_bp=tr_mean,
                               mse_oos_r2=1-np.sum((yy-part.forecast_bp)**2)/np.sum((yy-tr_mean)**2),
                               direction_accuracy=(part.hold==(yy>0)).mean(), zero_advantages=(yy==0).sum(),
                               buy_filled=part.buy_filled.sum(), sell_filled=part.sell_filled.sum()))
            for reference in ("hold","switch","guard"):
                vals = calendar_series(part, "gain_vs_"+reference)
                for length in (3,6,12):
                    point,lo,hi = estimate(vals, blocks(length))
                    policies.append(dict(pool=pool,capital=cap,subset=name,reference=reference,block=length,
                                         training_constant=fixed,point_bp=point,low_bp=lo,high_bp=hi))
                if name == "all":
                    calendar_pred.extend(dict(pool=pool,capital=cap,date=d,reference=reference,gain_bp=v)
                                         for d,v in zip(TEST_DATES, vals))
    for (pool,cap), f in events.loc[events.scenario.eq("base") & events.date.isin(TEST_DATES)].groupby(["pool","capital"]):
        for status, n in f.status.value_counts().items():
            counts.append(dict(pool=pool,capital=cap,status=status,events=n,total_candidates=len(f)))
    tr_common = train.loc[train.capital.eq(20_000)]
    cuts = tr_common.new_lot_share.quantile([1/3,2/3]).to_numpy()
    model_dict["training_lot_share_tercile_boundaries"] = cuts.tolist()
    mechanism, conditional, switches = [], [], []
    for pool in ("300","500"):
        b = test.loc[test.pool.eq(pool) & test.capital.eq(20_000)].copy()
        b["group"] = cut_scores(b.new_lot_share, cuts)
        keys = ["date","pair"]
        eligible = b[keys+["group","new_lot_share"]]
        source = events.loc[events.pool.eq(pool) & events.date.isin(TEST_DATES) & events.ownable &
                            events.capital.isin((20_000,500_000))]
        for scen,f in source.groupby("scenario"):
            w = f.pivot(index=keys,columns="capital",values="hold_advantage_bp").reset_index().merge(
                eligible,on=keys,validate="one_to_one")
            assert w[[20_000,500_000]].notna().all().all()
            w["difference"] = w[20_000]-w[500_000]
            gvals={}
            for g,part in w.groupby("group"):
                gvals[g] = calendar_series(part,"difference",np.nan)
                val,lo,hi=estimate(gvals[g],blocks(6))
                conditional.append(dict(pool=pool,scenario=scen,group=g,events=len(part),
                                        months=part.date.nunique(),mean_lot_share=part.new_lot_share.mean(),
                                        difference_bp=val,low_bp=lo,high_bp=hi))
            if not {"low","high"} <= set(gvals):
                continue
            for length in (3,6,12):
                idx=blocks(length)
                draws=np.nanmean(gvals["high"][idx],axis=1)-np.nanmean(gvals["low"][idx],axis=1)
                low,high=np.nanquantile(draws,[.025,.975])
                mechanism.append(dict(pool=pool,scenario=scen,block=length,
                                      high_minus_low_bp=np.nanmean(gvals["high"])-np.nanmean(gvals["low"]),
                                      low_bp=low,high_bp=high,valid_draws=np.isfinite(draws).sum()))
            p=f.merge(eligible[keys],on=keys,validate="many_to_one")
            for cap,part in p.groupby("capital"):
                switches.append(dict(pool=pool,scenario=scen,capital=cap,common_events=len(part),
                                     fraction_filled=part.buy_filled.mean(),d2_cash_share=(
                                         part.cash_left_after_buy/part.initial_slot).mean(),
                                     mean_execution_cost_bp=(10000*part.execution_cost/part.initial_slot).mean(),
                                     mean_hold_advantage_bp=part.hold_advantage_bp.mean()))
    tables={"forecast_scores":scores,"policy_value":policies,"calendar_value":calendar_pred,
            "calibration":calibration,"execution_counts":counts,"friction_groups":conditional,
            "mechanism_contrasts":mechanism,"scenario_summary":switches}
    for name,rows in tables.items():
        pd.DataFrame(rows).to_csv(out/(name+".csv"),index=False)
    (out/"model.json").write_text(json.dumps(model_dict,indent=2)+"\n",encoding="utf8")


def run(panel_path, out):
    out.mkdir(parents=True,exist_ok=True)
    panel=pd.read_csv(panel_path,dtype=str,keep_default_na=False)
    events=decisions(panel)
    events.to_csv(out/"decision_ledgers.csv.gz",index=False,compression={"method":"gzip","mtime":0})
    analyze(events,out)
    hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (panel_path, ROOT/"STUDY_PLAN.md")}
    (out/"input_hashes.json").write_text(json.dumps(hashes,indent=2)+"\n",encoding="utf8")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--panel",type=Path,default=ROOT/"data/generated/panel.csv.gz")
    parser.add_argument("--out",type=Path,default=ROOT/"results")
    args=parser.parse_args()
    run(args.panel,args.out)

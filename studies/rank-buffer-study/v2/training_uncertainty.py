"""Sensitivity to fitting-period uncertainty, resampling both disjoint calendar periods."""
from pathlib import Path

import numpy as np
import pandas as pd

from v2.predict import fit
from v2.study import TEST_DATES

ROOT = Path(__file__).resolve().parent


def sample_months(rng, n, length=6):
    starts = rng.integers(n, size=(n+length-1)//length)
    return ((starts[:, None]+np.arange(length)) % n).ravel()[:n]


def run(out, draws=2000):
    ledger = pd.read_csv(out/"decision_ledgers.csv.gz")
    train = ledger.loc[ledger.ownable & ledger.pool.eq(300) & ledger.scenario.eq("base") &
                       ledger.next_d1.lt("2021-01-01")].reset_index(drop=True)
    test = ledger.loc[ledger.ownable & ledger.pool.eq(500) & ledger.scenario.eq("base") &
                      ledger.capital.eq(20000) & ledger.date.isin(TEST_DATES)].copy()
    months = pd.period_range("2016-02","2020-11",freq="M").astype(str)
    assert set(train.date) <= set(months)
    indices = [np.flatnonzero(train.date.eq(m)) for m in months]
    test_ids = pd.Index(TEST_DATES).get_indexer(test.date)
    denominator = np.bincount(test_ids,minlength=60).clip(min=1)
    y = test.hold_advantage_bp.to_numpy()
    fixed_action = fit(train).predict(test)>0
    stats = []
    rng = np.random.default_rng(70032026)
    for _ in range(draws):
        training_draw = sample_months(rng,len(months))
        selected = [indices[m] for m in training_draw]
        boot = train.iloc[np.concatenate(selected)].copy()
        # Distinct calendar copies must each receive a date's weight.
        boot["date"] = np.repeat(np.arange(len(months)),[len(a) for a in selected])
        actions = fit(boot).predict(test)>0
        evaluation_draw = sample_months(rng,60)
        gains = []
        for ref in (1,0):
            month_gains = np.bincount(test_ids,weights=(actions.astype(int)-ref)*y,minlength=60)/denominator
            gains.append(month_gains[evaluation_draw].mean())
        stats.append([*gains,(actions!=fixed_action).mean(),actions.mean()])
    vals = np.asarray(stats)
    names = ["gain_vs_hold_bp","gain_vs_switch_bp","share_action_flips","share_predicted_hold"]
    records=[]
    for name,col in zip(names,vals.T):
        low,med,high=np.quantile(col,[.025,.5,.975])
        records.append(dict(measure=name,draws=draws,mean=col.mean(),median=med,p025=low,p975=high))
    pd.DataFrame(records).to_csv(out/"training_uncertainty.csv",index=False)


if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,default=ROOT/"results")
    run(p.parse_args().out)

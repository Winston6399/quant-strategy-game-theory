"""Intersect frozen opportunity pairs with flagged ex-price discrepancies and terminal exits.

This audit observes order feasibility. No forecast, fit, return or branch wealth is recorded.
"""
import argparse
from collections import defaultdict
import json
from pathlib import Path

import pandas as pd

from v2.engine import evaluate_switch
from v2.study import CAPITALS, pairs


def exposure(panel_dir):
    panel = pd.read_csv(panel_dir/"panel.csv.gz",dtype=str,keep_default_na=False)
    discrepancy = pd.read_csv(panel_dir/"action_discrepancies.csv",dtype=str,keep_default_na=False)
    issues = defaultdict(list)
    for r in discrepancy.itertuples(index=False):
        issues[r.symbol].append((r.date,"factor_discrepancy"))
    correction = pd.read_csv(Path(__file__).with_name("issuer_actions.csv"))
    for r in correction.itertuples(index=False):
        issues[r.symbol].append((r.ex_date,"verified_cash_correction"))
    exits = panel.loc[panel.delist_date.ne(""),["symbol","delist_date"]].drop_duplicates()
    for r in exits.itertuples(index=False):
        issues[r.symbol].append((r.delist_date,"zero_recovery"))
    rows = []
    sample_counts = defaultdict(int)
    pool_ids = tuple(p for p in ("300","500","1000") if "rank"+p in panel)
    for pool,old,new in pairs(panel,pools=pool_ids):
        signal,first,second,end = (old[k] for k in ("signal_date","d1_date","d2_date","next_d1_date"))
        sample = ("time2026_"+pool if first >= "2026-01-01" else
                  "fit300" if pool=="300" and end < "2021-01-01" else
                  ("validation"+pool if first >= "2021-01-01" else "outside_analysis"))
        sample_counts[sample] += 1
        for role,r in (("incumbent",old),("candidate",new)):
            for day,kind in issues[r["symbol"]]:
                if role == "incumbent" and not signal < day <= end:
                    continue
                if role == "candidate" and not first < day <= end:
                    continue
                for cap in CAPITALS:
                    ledger = evaluate_switch(old,new,cap)
                    ownable = ledger["ownable"]
                    hold = role=="incumbent" and ownable
                    switch = False
                    sizing = False
                    if ownable:
                        if role == "incumbent":
                            switch = day <= first or not ledger["sell_filled"]
                        else:
                            switch = day > second and ledger["buy_filled"]
                            sizing = day <= second and ledger["sell_filled"]
                    rows.append(dict(sample=sample,pool=pool,signal_date=signal,d1_date=first,
                                     old=old["symbol"],new=new["symbol"],capital=cap,
                                     flagged_symbol=r["symbol"],flag_date=day,flag_kind=kind,role=role,
                                     old_ownable=int(ownable),hold_branch_exposed=int(hold),
                                     switch_branch_exposed=int(switch),candidate_sizing_exposed=int(sizing),
                                     baseline_exposed=int(hold or switch or sizing)))
    columns = ["sample","pool","signal_date","d1_date","old","new","capital","flagged_symbol",
               "flag_date","flag_kind","role","old_ownable","hold_branch_exposed",
               "switch_branch_exposed","candidate_sizing_exposed","baseline_exposed"]
    table = pd.DataFrame(rows,columns=columns)
    table.to_csv(panel_dir/"pair_action_flags.csv",index=False,lineterminator="\n")
    selected = table[table.baseline_exposed.eq(1)]
    key = ["sample","pool","d1_date","old","new","flag_date","flagged_symbol","flag_kind","role"]
    event_rows = table.drop_duplicates(key)
    used = selected.drop_duplicates(key)
    out = dict(flagged_security_dates=len(discrepancy),terminal_securities=len(exits),
               constructed_opportunities=dict(sample_counts),
               event_flag_intersections=event_rows.groupby(["sample","flag_kind"]).size().to_dict(),
               baseline_exposed_event_flags=used.groupby(["sample","flag_kind"]).size().to_dict())
    # Write tuple keys as named rows for portability.
    for name in ("event_flag_intersections","baseline_exposed_event_flags"):
        out[name] = [dict(sample=s,flag_kind=k,count=v) for (s,k),v in sorted(out[name].items())]
    (panel_dir/"pair_action_audit.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8")
    print(json.dumps(out,indent=2))
    print(used[key].to_string(index=False))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    exposure(p.parse_args().directory)

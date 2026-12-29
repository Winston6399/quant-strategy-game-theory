"""Build a separate month-end cash and share bridge for the continuous portfolio analysis."""
import argparse
import json
from pathlib import Path
from zipfile import ZipFile

import numpy as np
import pandas as pd

from data_pipeline.build_stock_panel import SNAPSHOT, daily
from v2.data.build import ACTION_HASH, TAIL_HASH, Events, digest, distributions_with_corrections, quotes, timeline


def build(archive, distributions, tail, directory):
    for path, expected in ((archive,SNAPSHOT), (distributions,ACTION_HASH), (tail,TAIL_HASH)):
        if digest(path) != expected:
            raise ValueError(f"Unexpected raw input: {path.name}")
    actions = distributions_with_corrections(distributions, tail)
    columns = ["d1_date","d2_date","next_d1_date","symbol","d2_next_factor","d2_next_cash",
               "delist_date","exit_price"]
    panel = pd.read_csv(directory/"panel.csv.gz",usecols=columns)
    records = []
    with ZipFile(archive) as z:
        dates = z.read("cn_data/calendars/day.txt").decode().splitlines()
        sessions = {dates[a]:n-1 for _,a,_,n in timeline(dates)}
        for symbol, group in panel.groupby("symbol", sort=False):
            data = {k:daily(z,symbol,k,len(dates)) for k in ("open","close","volume","up_limit","down_limit")}
            valid = (data["close"] > 0) & np.isfinite(data["close"]) & (data["volume"] > 0)
            last_index = np.maximum.accumulate(np.where(valid,np.arange(len(dates)),-1))
            events = Events(actions.get(symbol,[]))
            for bar in group.itertuples(index=False):
                i = sessions[bar.d1_date]
                mark_date = dates[i]
                terminal = "" if pd.isna(bar.delist_date) else bar.delist_date
                price = quotes(dates,data,last_index,i,events,terminal)
                f1, c1 = events.terms(bar.d2_date,mark_date)
                f2, c2 = events.terms(mark_date,bar.next_d1_date)
                # Sequential accrual gives C1 + F1*C2 per D2 share. Test both terms
                # against the separately constructed next-open outcome on every row.
                if abs(f1*f2 - bar.d2_next_factor)>1e-9 or abs(c1 + f1*c2 - bar.d2_next_cash)>1e-8:
                    raise ValueError(f"Broken entitlement bridge for {symbol}, {bar.d1_date}")
                ended = terminal and terminal <= mark_date
                records.append(dict(d1_date=bar.d1_date,symbol=symbol,month_end_date=mark_date,
                                    month_end_close=price["close"],month_end_traded=price["traded"],
                                    month_end_mark_source=("raw_close" if price["traded"] else price["mark_source"]),
                                    d2_to_monthend_factor=f1,d2_to_monthend_cash=c1,
                                    delist_date=terminal,exit_price=(bar.exit_price if ended else np.nan)))
    result = pd.DataFrame(records).sort_values(["d1_date","symbol"],kind="stable")
    if len(result) != len(panel) or result.duplicated(["d1_date","symbol"]).any():
        raise ValueError("Inconsistent month-end panel keys")
    outfile = directory/"monthend_marks.csv.gz"
    result.to_csv(outfile,index=False,float_format="%.12g",lineterminator="\n",
                  compression={"method":"gzip","compresslevel":6,"mtime":0})
    summary = dict(rows=len(result),unique_marks=result.month_end_date.nunique(),
                   last_mark=result.month_end_date.max(), bridge_checks=len(result),
                   source_counts=result.month_end_mark_source.value_counts().to_dict())
    (directory/"monthend_audit.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf8")
    print(json.dumps(summary,indent=2))


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("archive","distributions","tail","directory"):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    build(args.archive,args.distributions,args.tail,args.directory)

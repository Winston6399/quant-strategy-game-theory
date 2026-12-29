"""Point-in-time CSI 300 and CSI 500 stock panel at three consecutive decision anchors."""
import argparse
from bisect import bisect_right
from collections import Counter
from hashlib import file_digest
import json
from pathlib import Path
import re
from zipfile import ZipFile

import numpy as np
import pandas as pd

from data_pipeline.build_stock_panel import (
    SNAPSHOT, belongs, daily, financials, intervals, load_actions, summarize_events,
)


ACTION_HASH = "ec494c0049b038a9b46495ef13a9a520609ac831f97b6d5cf76a79e6e2c92afd"
TAIL_HASH = "2dec5c58654b193911b095d2e890429ad4b3ea4ea5c09d66d4b2b803122581fc"
POOLS = ("300", "500")
DAILY = ("open", "close", "factor", "volume", "up_limit", "down_limit", "total_mv")


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def distributions_with_corrections(distributions, tail):
    actions = load_actions(distributions)
    for sym, extra in load_actions(tail).items():
        actions[sym].extend(extra)
    verified = pd.read_csv(Path(__file__).with_name("issuer_actions.csv"))
    for r in verified.itertuples(index=False):
        if any(day == r.ex_date for day, _, _ in actions[r.symbol]):
            raise ValueError(f"Do not duplicate an issuer correction: {r.symbol} {r.ex_date}")
        actions[r.symbol].append((r.ex_date, r.cash_per_share, r.bonus_per_share))
    return actions


def timeline(dates, start="2016-01", end="2025-12", terminal="2026-01-05"):
    grouped = pd.Series(range(len(dates)), index=pd.DatetimeIndex(dates)).groupby(
        pd.DatetimeIndex(dates).to_period("M"))
    months = {str(m): v.to_numpy() for m, v in grouped}
    sessions = []
    for m in pd.period_range(start, end, freq="M"):
        first, second = months[str(m)][:2]
        following = months[str(m + 1)][0]
        sessions.append((first - 1, first, second, following))
    assert dates[sessions[-1][-1]] == terminal
    return sessions


class Events:
    def __init__(self, rows):
        self.rows = sorted(rows)
        self.days = [r[0] for r in self.rows]

    def terms(self, after, through):
        """Wealth received per share held immediately after the left endpoint."""
        left, right = bisect_right(self.days, after), bisect_right(self.days, through)
        return summarize_events(self.rows[left:right])


def clean_price(value):
    return round(float(value), 2) if np.isfinite(value) and value > 0 else np.nan


def quotes(dates, data, last_close_idx, i, events, delist):
    day = dates[i]
    up, down = clean_price(data["up_limit"][i]), clean_price(data["down_limit"][i])
    if delist and day >= delist:
        return dict(open=0., close=0., traded=0, mark_source="zero_recovery",
                    can_buy=0, can_sell=0, close_can_buy=0, close_can_sell=0,
                    up_limit=up, down_limit=down)
    raw_open = clean_price(data["open"][i])
    raw_close = clean_price(data["close"][i])
    traded = bool(np.isfinite(raw_open) and np.isfinite(raw_close) and data["volume"][i] > 0)
    if traded:
        return dict(open=raw_open, close=raw_close, traded=1, mark_source="raw_open",
                    can_buy=int(raw_open < up - .004), can_sell=int(raw_open > down + .004),
                    close_can_buy=int(raw_close < up - .004), close_can_sell=int(raw_close > down + .004),
                    up_limit=up, down_limit=down)
    # At a suspended opening only a past close is observable. Convert a stale
    # per-share quote to post-event units so entitlements cannot be double-counted.
    last = int(last_close_idx[i - 1]) if i > 0 else -1
    mark, source = np.nan, "no_previous_quote"
    if last >= 0:
        factor, cash = events.terms(dates[last], day)
        mark = (float(data["close"][last]) - cash) / factor
        if mark <= 0:
            raise ValueError(f"Nonpositive entitlement-adjusted stale mark at {day}")
        source = "carry_close" if factor == 1 and cash == 0 else "entitlement_adjusted_carry"
    return dict(open=mark, close=mark, traded=0, mark_source=source,
                can_buy=0, can_sell=0, close_can_buy=0, close_can_sell=0, up_limit=up, down_limit=down)


def find_discrepancies(symbol, dates, data, events, start, end):
    """Compare ex-price implied by the two sources on resumption or the actual ex-day."""
    out = []
    good = np.flatnonzero(np.isfinite(data["factor"]) & np.isfinite(data["close"]) & (data["volume"] > 0))
    for prev, now in zip(good, good[1:]):
        day = dates[now]
        if not start <= day <= end:
            continue
        mult, cash = events.terms(dates[prev], day)
        ratio = data["factor"][now] / data["factor"][prev]
        if abs(ratio - 1) <= 1e-5 and mult == 1 and cash == 0:
            continue
        previous_price = data["close"][prev]
        theoretical = (previous_price - cash) / mult
        vendor = previous_price / ratio
        if abs(theoretical - vendor) > max(.025, .001 * previous_price):
            out.append(dict(symbol=symbol, date=day, last_trade=dates[prev],
                            prev_close=previous_price, theoretical_ex=theoretical,
                            factor_ex=vendor, adjustment_ratio=ratio))
    return out


def add_quote(row, prefix, quote):
    for key in ("open", "traded", "mark_source", "can_buy", "can_sell", "up_limit", "down_limit"):
        row[f"{prefix}_{key}"] = quote[key]
    if prefix == "d1":
        for key in ("close", "close_can_buy", "close_can_sell"):
            row[f"{prefix}_{key}"] = quote[key]


def run(archive, distributions, tail, destination, pool_ids=POOLS, *, start="2016-01",
        end="2025-12", terminal="2026-01-05", tail_hash=TAIL_HASH):
    inputs = {p.name:digest(p) for p in (archive, distributions, tail)}
    if [inputs[p.name] for p in (archive, distributions, tail)] != [SNAPSHOT, ACTION_HASH, tail_hash]:
        raise ValueError("Input snapshot differs from the frozen replication. See data README.")
    actions = distributions_with_corrections(distributions, tail)
    inputs["issuer_actions.csv"] = digest(Path(__file__).with_name("issuer_actions.csv"))
    destination.mkdir(parents=True, exist_ok=True)
    rows, gaps, missed, cause_counts = [], [], [], Counter()
    with ZipFile(archive) as z:
        dates = z.read("cn_data/calendars/day.txt").decode().splitlines()
        sessions = timeline(dates,start,end,terminal)
        first_sig, last_sig = dates[sessions[0][0]], dates[sessions[-1][0]]
        cutoffs = [dates[s] for s, *_ in sessions]
        pools = {pool: intervals(z, "csi" + pool) for pool in pool_ids}
        members = {pool: {sym for sym, periods in pools[pool].items()
                          if re.fullmatch(r"(?:60\d{4}\.SH|00\d{4}\.SZ)", sym)
                          and any(a <= last_sig and b >= first_sig for a, b in periods)}
                   for pool in pool_ids}
        st = intervals(z, "st")
        with z.open("cn_data/stock_basic.csv") as f:
            stocks = pd.read_csv(f).set_index("ts_code")
        metadata = json.loads(z.read("cn_data/financial/fields.json"))["fields"]
        ids = [int(k) for k, v in metadata.items() if v["name"] in ("profit_dedt", "extra_item")]
        if len(ids) != 2:
            raise ValueError("Missing profit fields")
        all_symbols = sorted(set.union(*members.values()))
        for sym in all_symbols:
            if f"cn_data/features/{sym}/open.day.bin" not in z.NameToInfo:
                missed.append(sym)
                continue
            data = {k:daily(z, sym, k, len(dates)) for k in DAILY}
            live_close = np.isfinite(data["close"]) & (data["close"] > 0) & (data["volume"] > 0)
            last_close_idx = np.maximum.accumulate(np.where(live_close, np.arange(len(dates)), -1))
            records = financials(z, sym, cutoffs, ids)
            events = Events(actions.get(sym, []))
            delist = stocks.at[sym, "delist_date"]
            delist = str(delist) if pd.notna(delist) else ""
            discrepancies = find_discrepancies(sym, dates, data, events, dates[sessions[0][1]], dates[sessions[-1][-1]])
            gaps.extend(discrepancies)
            gap_days = [g["date"] for g in discrepancies]
            for (s, a, b, n), (profit, period, disclosure) in zip(sessions, records, strict=True):
                sig, d1, d2, nxt = dates[s], dates[a], dates[b], dates[n]
                if (delist and delist <= sig) or last_close_idx[s] < 0:
                    continue
                member = {p:belongs(sig, pools[p].get(sym, [])) for p in pool_ids}
                cap = data["total_mv"][s] * 10000
                is_st = belongs(sig, st.get(sym, []))
                if is_st:
                    reason = "ST"
                elif not live_close[s]:
                    reason = "no_signal_trade"
                elif not np.isfinite(cap) or cap <= 0:
                    reason = "missing_cap"
                elif not np.isfinite(profit):
                    reason = "missing_or_stale_profit"
                elif profit <= 0:
                    reason = "nonpositive_profit"
                else:
                    reason = "eligible"
                row = dict(symbol=sym, signal_date=sig, d1_date=d1, d2_date=d2, next_d1_date=nxt,
                           signal_close=clean_price(data["close"][s]), signal_status=reason,
                           earnings_yield=(profit / cap if reason == "eligible" else np.nan),
                           report_period=period, latest_disclosure=disclosure,
                           delist_date=(delist if delist and delist <= nxt else ""),
                           exit_price=(0. if delist and delist <= nxt else np.nan))
                for p in pool_ids:
                    row["member" + p] = int(member[p])
                    if member[p]:
                        cause_counts[(p,reason)] += 1
                for prefix, i in (("d1", a), ("d2", b), ("next_d1", n)):
                    add_quote(row, prefix, quotes(dates, data, last_close_idx, i, events, delist))
                for name, left, right in (("pre_d1", sig, d1), ("d1_d2", d1, d2), ("d2_next", d2, nxt)):
                    f, c = events.terms(left, right)
                    row[f"{name}_factor"], row[f"{name}_cash"] = f, c
                    row[f"{name}_action_flags"] = bisect_right(gap_days,right) - bisect_right(gap_days,left)
                rows.append(row)
    if missed:
        raise ValueError(f"Missing historical quote files {missed}")
    frame = pd.DataFrame(rows).sort_values(["d1_date","symbol"], kind="stable")
    coverage = pd.DataFrame(index=sorted(frame.d1_date.unique()))
    coverage.index.name = "d1_date"
    for p in pool_ids:
        member = frame["member" + p].eq(1)
        eligible = frame.earnings_yield.where(member)
        frame["rank" + p] = eligible.groupby(frame.d1_date).rank(ascending=False, method="first").astype("Int64")
        coverage["members" + p] = frame.groupby("d1_date")["member" + p].sum()
        coverage["eligible" + p] = frame.groupby("d1_date")["rank" + p].count()
    if len(pool_ids)>1:
        overlaps = frame[["member"+p for p in pool_ids]].sum(axis=1).gt(1)
        coverage["simultaneous_members"] = overlaps.groupby(frame.d1_date).sum()
    for c in ("latest_disclosure","report_period"):
        frame[c] = frame[c].astype("Int64")
    if frame.duplicated(["d1_date","symbol"]).any() or len(coverage) != len(sessions):
        raise ValueError("Month or key integrity failure")
    tmp = destination/"panel.pending.csv.gz"
    frame.to_csv(tmp,index=False,float_format="%.12g",lineterminator="\n",compression={"method":"gzip","mtime":0,"compresslevel":6})
    tmp.replace(destination/"panel.csv.gz")
    coverage.to_csv(destination/"coverage.csv",lineterminator="\n")
    pd.DataFrame(gaps).to_csv(destination/"action_discrepancies.csv",index=False,float_format="%.12g",lineterminator="\n")
    eligible_rows = frame[frame[["rank"+p for p in pool_ids]].notna().any(axis=1)]
    if (eligible_rows.latest_disclosure.astype(str) > eligible_rows.signal_date.str.replace("-","")).any():
        raise ValueError("Disclosure later than signal")
    summary = dict(rows=len(frame), dates=len(sessions), first_d1=frame.d1_date.min(), final_mark=frame.next_d1_date.max(),
                   union_symbols=len(all_symbols), ever_main_board={p:len(members[p]) for p in pool_ids},
                   common_symbols_over_history=(len(set.intersection(*members.values())) if len(pool_ids)>1 else None),
                   max_simultaneous_members=(int(coverage.simultaneous_members.max()) if len(pool_ids)>1 else None), inputs_sha256=inputs,
                   action_flags=len(gaps), selection_counts={p:{r:c for (k,r),c in cause_counts.items() if k==p} for p in pool_ids},
                   delisted_symbols_in_window=int(frame.loc[frame.exit_price.notna(),"symbol"].nunique()),
                   open_mark_sources={prefix:frame[f"{prefix}_mark_source"].value_counts().to_dict()
                                      for prefix in ("d1","d2","next_d1")})
    with (destination/"audit.json").open("w",encoding="utf-8") as stream:
        json.dump(summary,stream,indent=2)
    print(json.dumps(summary,indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("archive","distributions","tail","destination"):
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    run(args.archive,args.distributions,args.tail,args.destination)

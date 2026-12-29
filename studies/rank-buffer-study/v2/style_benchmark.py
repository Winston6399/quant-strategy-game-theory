"""Add a style-matched, whole-lot CSI 500 ETF to the 2021–2025 account comparison."""
import argparse
import csv
import hashlib
import json
import math
import tempfile
from itertools import groupby
from pathlib import Path
from statistics import fmean

import duckdb

from analyze import CAPITALS, interval, write_table
from benchmark.fetch_etf import BASE, CALENDAR_URL, fetch
from v2.portfolio import Account, etf_month

FUND = "510500"
PRICE_URL = BASE + "data/etf_1m/SH/510500.parquet"
PRICE_SHA = "84c9af5007a9be475703bb265abccb6fb738f55eeca057eac215fe7ce203119a"
CALENDAR_SHA = "8ea17cdde3140aa0151d74772c8a8a8517fe926383af4f53ef38e9503061d9ea"
# (Record date, ex-date, payment date, CNY per share). See STYLE_BENCHMARK.md.
DIVIDENDS = [("2024-05-16", "2024-05-17", "2024-05-22", 0.087),
             ("2025-01-15", "2025-01-16", "2025-01-21", 0.091)]
SPLIT_DAY = "2022-08-26"
SPLIT_RATIO = (114539, 100000)
MONTHS = [f"{year}-{month:02d}" for year in range(2021, 2026) for month in range(1, 13)]


def sha256(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def source_file(supplied, local, url, digest):
    path = supplied or local
    if supplied is None:
        path.write_bytes(fetch(url))
    if sha256(path) != digest:
        raise ValueError(f"Source hash mismatch at {path}")
    return path


def execution_quotes(bars, calendar):
    with calendar.open(encoding="utf-8-sig", newline="") as source:
        sessions = [r["date"] for r in csv.DictReader(source) if
                    r["is_trading_day"] == "True" and "2021" <= r["date"][:4] <= "2025"]
    with duckdb.connect() as conn:
        days = conn.execute("""
            SELECT strftime(timestamp,'%Y-%m-%d') AS day,
                   arg_min(open,timestamp), arg_max(close,timestamp),
                   strftime(min(timestamp),'%H:%M'), strftime(max(timestamp),'%H:%M'),
                   arg_min(volume,timestamp), arg_max(volume,timestamp),
                   count(*) - count(distinct timestamp),
                   count(*) FILTER (WHERE symbol != '510500' OR exchange != 'SH')
            FROM read_parquet(?) WHERE timestamp >= '2021-01-01' AND timestamp < '2026-01-01'
            GROUP BY day ORDER BY day
        """, [str(bars)]).fetchall()
    if [r[0] for r in days] != sessions or any(r[7] or r[8] for r in days):
        raise ValueError("Unexpected calendar, duplicate timestamp or asset in the archive")
    result = {}
    for month, group in groupby(days, key=lambda r: r[0][:7]):
        daily = list(group)
        d1, d2, end = daily[0], daily[1], daily[-1]
        if ((d1[4], d2[3], end[4]) != ("15:00", "09:30", "15:00")
                or min(d1[6], d2[5], end[6], d1[2], d2[1], end[2]) <= 0):
            raise ValueError(f"Missing executable or marking bar in {month}")
        income = 0.
        for record, ex_date, pay, amount in DIVIDENDS:
            if ex_date[:7] == month:
                if not (d2[0] <= record < ex_date <= pay <= end[0]
                        and all(s in sessions for s in (record, ex_date, pay))):
                    raise ValueError("Distribution requires a separate entitlement ledger")
                income += amount
        if month == SPLIT_DAY[:7] and not (d2[0] < SPLIT_DAY < end[0] and SPLIT_DAY in sessions):
            raise ValueError("Conversion is outside the modeled interval")
        result[month] = (d1[0], d2[0], end[0], d1[2], d2[1], end[2], income)
    if list(result) != MONTHS:
        raise ValueError("Expected 60 ordered calendar months")
    return result, len(sessions)


def fund_paths(quotes):
    rows, summary = [], []
    for capital in CAPITALS:
        for policy in ("ETF_cash", "ETF_reinvest"):
            account = Account(capital)
            observations = []
            peak, drawdown = capital, 0.
            for month, quote in quotes.items():
                num, den = SPLIT_RATIO if month == SPLIT_DAY[:7] else (1, 1)
                row = etf_month(account, quote, policy == "ETF_reinvest", symbol=FUND,
                                split_numerator=num, split_denominator=den)
                tags = dict(symbol=FUND, capital=capital, policy=policy)
                observations.append(tags | row | dict(shares=account.positions.get(FUND, 0)))
                peak = max(peak, account.nav)
                drawdown = min(drawdown, account.nav / peak - 1)
            rows.extend(observations)
            summary.append(tags | dict(terminal_nav=account.nav, cagr=(account.nav/capital)**.2-1,
                                       max_monthly_drawdown=drawdown,
                                       mean_cash_weight=fmean(r["cash_weight"] for r in observations),
                                       cost=sum(r["cost"] for r in observations),
                                       accrued_cash=sum(r["accrued_cash"] for r in observations),
                                       filled_buys=sum(r["filled_buys"] for r in observations)))
    return rows, summary


def paired_comparisons(monthly, funds):
    with monthly.open(encoding="utf-8-sig", newline="") as stream:
        existing = list(csv.DictReader(stream))
    contrasts = []
    for capital in CAPITALS:
        for fund_mode in ("ETF_cash", "ETF_reinvest"):
            baseline = [r for r in funds if r["capital"] == capital and r["policy"] == fund_mode]
            for pool, policy in (("500", "K10"), ("500", "K20"), ("500", "model"), ("ETF", fund_mode)):
                actual = sorted([r for r in existing if int(r["capital"]) == capital
                                 and r["policy"] == policy and r["pool"] == pool], key=lambda r: r["month"])
                if [r["date"] for r in actual] != [r["date"] for r in baseline]:
                    raise ValueError("Month-end observations do not coincide")
                diffs = [1200 * (math.log1p(float(a["monthly_return"])) - math.log1p(b["monthly_return"]))
                         for a, b in zip(actual, baseline, strict=True)]
                lo, hi = interval(diffs)
                contrasts.append(dict(pool=pool if pool == "500" else "510300", capital=capital,
                                      policy=policy, comparator=FUND+"_"+fund_mode, months=len(diffs),
                                      annual_log_diff_pp=fmean(diffs), low_pp=lo, high_pp=hi))
    return contrasts


def run(bars, calendar, portfolio_monthly, out):
    with tempfile.TemporaryDirectory() as temporary:
        tmp = Path(temporary)
        prices = source_file(bars, tmp/"prices.parquet", PRICE_URL, PRICE_SHA)
        sessions = source_file(calendar, tmp/"calendar.csv", CALENDAR_URL, CALENDAR_SHA)
        quotes, n_sessions = execution_quotes(prices, sessions)
    rows, summary = fund_paths(quotes)
    paired = paired_comparisons(portfolio_monthly, rows)
    out.mkdir(parents=True, exist_ok=True)
    for name, table in (("monthly", rows), ("summary", summary), ("contrasts", paired)):
        write_table(out / f"style_benchmark_{name}.csv", table)
    manifest = dict(symbol=FUND, first=MONTHS[0], last=MONTHS[-1], trading_days=n_sessions,
                    quotes_url=PRICE_URL, quotes_sha256=PRICE_SHA, calendar_url=CALENDAR_URL,
                    calendar_sha256=CALENDAR_SHA, portfolio_sha256=sha256(portfolio_monthly),
                    distributions=DIVIDENDS, split_day=SPLIT_DAY, split_ratio=SPLIT_RATIO)
    (out/"style_benchmark_run.json").write_text(json.dumps(manifest, indent=2)+"\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bars", type=Path, help="Use a local copy of the pinned raw minute archive")
    parser.add_argument("--calendar", type=Path, help="Use a local copy of the pinned market calendar")
    parser.add_argument("--portfolio-monthly", type=Path, default=Path("v2/results/portfolio_monthly.csv"))
    parser.add_argument("--out", type=Path, default=Path("v2/results"))
    run(**vars(parser.parse_args()))

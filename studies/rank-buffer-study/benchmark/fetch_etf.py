"""Build a local, unadjusted 510300 panel and a provenance manifest. Python 3.10+."""

import argparse
import csv
import hashlib
import io
import json
import re
import tempfile
import time
from collections import defaultdict
from datetime import date, datetime, timezone
from decimal import Decimal
from html.parser import HTMLParser
from pathlib import Path
from urllib.request import Request, urlopen


FUND = "510300"
FIRST_SAMPLE = "2015-01-01"
FUND_ACTIONS = "https://fundf10.eastmoney.com/fhsp_510300.html"
REVISION = "4b7e48c1e8265cc7d25baee55879dd5bbb24f74d"
BASE = f"https://huggingface.co/datasets/neigezhu/china-etf-1min-ohlcv/resolve/{REVISION}/"
QUOTE_URL = BASE + "data/etf_1m/SH/510300.parquet"
CALENDAR_URL = BASE + "metadata/market_calendar.csv"
DEFAULT_DIR = Path(__file__).resolve().parent / "local"
FIELDS = [
    "date", "symbol", "rank", "open", "close", "can_buy", "can_sell",
    "asset_type", "lot_size", "open_share_factor", "pre_open_cash",
    "end_share_factor", "post_open_cash", "exit_cash", "mark_date",
]


def fetch(url):
    request = Request(url, headers={"User-Agent": "Mozilla/5.0"})
    for attempt in range(3):
        try:
            with urlopen(request, timeout=30) as response:
                return response.read()
        except OSError:
            if attempt == 2:
                raise
            time.sleep(2**attempt)


class TableRows(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.rows = []
        self.row = None
        self.cell = None

    def handle_starttag(self, tag, attrs):
        if tag == "tr":
            self.row = []
        elif tag in {"td", "th"} and self.row is not None:
            self.cell = []

    def handle_data(self, data):
        if self.cell is not None:
            self.cell.append(data)

    def handle_endtag(self, tag):
        if tag in {"td", "th"} and self.cell is not None:
            self.row.append("".join(self.cell).strip())
            self.cell = None
        elif tag == "tr" and self.row is not None:
            self.rows.append(self.row)
            self.row = None


def cash_events(document, first, last):
    parser = TableRows()
    parser.feed(document.decode("utf-8-sig"))
    cash = {}
    observed = 0
    for row in parser.rows:
        if len(row) < 4 or not re.fullmatch(r"\d{4}年", row[0]):
            continue
        if len(row) == 4:
            if first <= row[1] <= last:
                raise ValueError(f"Review share conversion before using prices: {row!r}")
            continue
        if len(row) != 5:
            raise ValueError(f"Unexpected corporate action: {row!r}")
        _, record, ex, payment, pay = row
        match = re.fullmatch(r"每10份派现金([\d.]+)元", payment)
        if not match or not record < ex <= pay:
            raise ValueError(f"Unexpected cash distribution: {row!r}")
        observed += 1
        if first <= ex <= last:
            if ex[:7] != pay[:7]:
                raise ValueError("Monthly cash model needs a receivables account for this event")
            if ex in cash:
                raise ValueError(f"Duplicate distribution on {ex}")
            cash[ex] = (Decimal(match.group(1)) / 10, pay)
    if observed == 0:
        raise ValueError("No cash distributions found on the fund history page")
    return cash


def daily_series(parquet, calendar, first, last):
    import duckdb

    conn = duckdb.connect()
    try:
        rows = conn.execute("""
            SELECT strftime(timestamp, '%Y-%m-%d') AS day,
                   arg_min(open, timestamp), arg_max(close, timestamp),
                   min(timestamp)::TIME, max(timestamp)::TIME,
                   arg_min(volume, timestamp), arg_max(volume, timestamp),
                   count(*) - count(DISTINCT timestamp)
            FROM read_parquet(?)
            WHERE symbol = '510300' AND exchange = 'SH'
            GROUP BY day ORDER BY day
        """, [str(parquet)]).fetchall()
    finally:
        conn.close()
    days = [row for row in rows if first <= row[0] <= last]
    trading_days = [r["date"] for r in csv.DictReader(io.StringIO(calendar.decode("utf-8-sig")))
                    if r["is_trading_day"] == "True" and first <= r["date"] <= last]
    if [row[0] for row in days] != trading_days:
        raise ValueError("ETF trading dates disagree with the exchange calendar in the source snapshot")
    return days


def build(start, end, output, actions_file, bars_file, calendar_file):
    first = start + "-01"
    last = end + "-31"
    if first < FIRST_SAMPLE or first > last or end > "2026-07":
        raise ValueError("Specify complete months between 2015-01 and 2026-07")
    document = actions_file.read_bytes() if actions_file else fetch(FUND_ACTIONS)
    events = cash_events(document, first, last)
    calendar = calendar_file.read_bytes() if calendar_file else fetch(CALENDAR_URL)
    with tempfile.TemporaryDirectory() as tmp:
        if not bars_file:
            bars_file = Path(tmp) / "510300.parquet"
            bars_file.write_bytes(fetch(QUOTE_URL))
        days = daily_series(bars_file, calendar, first, last)
        bars_hash = hashlib.sha256(bars_file.read_bytes()).hexdigest()
    months = defaultdict(list)
    for row in days:
        if row[-1] or min(row[1:3]) <= 0:
            raise ValueError(f"Duplicate timestamp or nonpositive reference price: {row[0]}")
        months[row[0][:7]].append(row)
    expected = (int(end[:4]) - int(first[:4])) * 12 + int(end[5:7]) - int(first[5:7]) + 1
    if len(months) != expected:
        raise ValueError(f"Expected {expected} months, got {len(months)}")
    left = set(events)
    records = []
    for bars in months.values():
        opening_day, opening_price = bars[0][:2]
        closing_day, _, closing_price = bars[-1][:3]
        if (str(bars[0][3]) != "09:30:00" or str(bars[-1][4]) != "15:00:00"
                or min(bars[0][5], bars[-1][6]) <= 0):
            raise ValueError(f"Check tradability of monthly opening/closing mark for {opening_day}")
        pre = post = Decimal(0)
        for day, *_ in bars:
            if day not in events:
                continue
            amount, pay = events[day]
            if day == opening_day:
                if pay != day:
                    raise ValueError("First-day ex-date with later payment requires a separate receivables ledger")
                pre += amount
            else:
                post += amount
            left.remove(day)
        records.append(dict(date=opening_day, symbol=FUND, rank="", open=f"{opening_price:.3f}",
                            close=f"{closing_price:.3f}", can_buy=1, can_sell=1, asset_type="etf",
                            lot_size=100, open_share_factor=1, pre_open_cash=pre,
                            end_share_factor=1, post_open_cash=post, exit_cash="", mark_date=closing_day))
    if left:
        raise ValueError(f"Cash events lack a daily observation: {sorted(left)}")
    output.mkdir(parents=True, exist_ok=True)
    csvfile = output / "etf_monthly.csv"
    with csvfile.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=FIELDS, lineterminator="\n")
        writer.writeheader()
        writer.writerows(records)
    manifest = dict(retrieved_utc=datetime.now(timezone.utc).isoformat(), symbol=FUND,
                    first_open=records[0]["date"], last_close=records[-1]["mark_date"],
                    months=len(records), cash_events=len(events),
                    cash_per_unit_sum=str(sum((v[0] for v in events.values()), Decimal(0))),
                    cash_history_url=FUND_ACTIONS, observed_months=start + "/" + end,
                    cash_history_sha256=hashlib.sha256(document).hexdigest(),
                    sha256_csv=hashlib.sha256(csvfile.read_bytes()).hexdigest(), trading_days=len(days),
                    quote_url=QUOTE_URL, bars_sha256=bars_hash, calendar_url=CALENDAR_URL,
                    calendar_sha256=hashlib.sha256(calendar).hexdigest())
    (output / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"{csvfile}: {manifest['months']} months, {len(events)} cash events, "
          f"from {manifest['first_open']} to {manifest['last_close']}")


def month(value):
    try:
        result = date.fromisoformat(value + "-01").strftime("%Y-%m")
    except ValueError as error:
        raise argparse.ArgumentTypeError("Expected YYYY-MM") from error
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=month, default="2015-01")
    parser.add_argument("--end", type=month, default="2025-12")
    parser.add_argument("--output", type=Path, default=DEFAULT_DIR)
    parser.add_argument("--actions-file", type=Path, help="Read a cached Eastmoney dividend HTML page")
    parser.add_argument("--bars-file", type=Path, help="Read a cached pinned 510300 minute Parquet")
    parser.add_argument("--calendar-file", type=Path, help="Read a cached pinned calendar CSV")
    args = parser.parse_args()
    build(args.start, args.end, args.output, args.actions_file, args.bars_file, args.calendar_file)

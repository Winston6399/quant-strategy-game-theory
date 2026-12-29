"""Secondary full-account test of the frozen intent-to-switch forecast."""
import argparse
import csv
import gzip
import hashlib
import json
import math
from collections import defaultdict
from contextlib import ExitStack
from dataclasses import dataclass, field, fields, replace
from itertools import groupby
from pathlib import Path
from types import SimpleNamespace

from analyze import CAPITALS, interval, write_table
from v2.engine import BASE, _entitlements, _frozen_order, _ticket, prepare_security


@dataclass
class Account:
    capital: int
    cash: float = field(init=False)
    nav: float = field(init=False)
    positions: dict = field(default_factory=dict)
    last_marks: dict = field(default_factory=dict)
    last_date: str = ""

    def __post_init__(self):
        self.cash = self.nav = self.capital


def frozen_forecaster(path):
    import pandas as pd
    from v2.predict import FEATURES, Forecast, signal_features
    params = json.loads(path.read_text(encoding="utf-8"))
    if params["features"] != FEATURES or not params["training_last_exit"] < "2021-01-01":
        raise ValueError("Expected the frozen earlier-period CSI 300 model and feature order")
    model = Forecast(**{f.name: params[f.name] for f in fields(Forecast)})
    def forecast(old, new, rank_field, nav):
        return float(model.predict(pd.DataFrame([signal_features(old, new, rank_field, nav)]))[0])
    return forecast


def decisions(positions, quotes, rank_field, policy, nav, forecast):
    """Construct all exits and named replacement candidates at signal close."""
    def rank(s):
        value = quotes[s][rank_field]
        return int(value) if value not in (None, "") else math.inf
    cutoff = 10 if policy == "K10" else 20
    mandatory = sorted((s for s in positions if rank(s) > cutoff), key=lambda s: (-rank(s), s))
    targets = sorted((s for s in quotes if s not in positions and rank(s) <= 10), key=rank)
    # First reserve the best candidates for vacancies whose existence does not depend on a forecast.
    owners = [None] * (10 - len(positions)) + mandatory
    orders = list(zip(owners, targets))
    sell = list(mandatory)
    choices = []
    if policy == "model":
        discretionary = sorted((s for s in positions if 10 < rank(s) <= 20), key=rank)
        for old, new in zip(discretionary, targets[len(owners):]):
            pred = forecast(quotes[old], quotes[new], rank_field, nav)
            choices.append((old, new, pred))
            if pred <= 0:
                sell.append(old)
                orders.append((old, new))
    return sell, orders, choices


def apply_actions(account, rates, marks, day):
    """Apply a single interval once per holder. Return the newly accrued entitlement cash."""
    income = 0.
    for s, shares in list(account.positions.items()):
        factor, per_share, delist, recovery = rates[s]
        ended = bool(delist and delist <= day)
        price = float(recovery) if ended else float(marks[s])
        if not math.isfinite(price) or price < 0 or (not ended and price == 0):
            raise ValueError(f"Invalid position mark on {day}: {s}")
        qty, cash, _ = _entitlements(shares, float(factor), float(per_share), price)
        income += cash
        if ended or qty == 0:
            income += qty * price
            del account.positions[s]
        else:
            account.positions[s] = qty
    return income


def stock_month(account, rows, ends, pool, policy, forecast):
    sample = next(iter(rows.values()))
    d1, d2, signal = sample["d1_date"], sample["d2_date"], sample["signal_date"]
    if account.last_date and account.last_date != signal:
        raise ValueError("Signal date does not coincide with prior month-end mark")
    previous = account.nav
    starting = dict(account.positions)
    sell, orders, choices = decisions(starting, rows, "rank"+pool, policy, previous, forecast)
    symbols = set(starting) | {s for _, s in orders}
    bars = {}
    for s in symbols:
        r = rows[s]
        # Suspension can make the signal close unavailable for a compelled exit.
        # Such a row cannot score a model pair. Use the known portfolio marking price.
        bars[s] = prepare_security(r if r["signal_close"] not in ("", None)
                                   else r | {"signal_close": account.last_marks[s]})
    def actions(prefix, price_field, day):
        rates = {s:(rows[s][prefix+"_factor"], rows[s][prefix+"_cash"],
                    bars[s].delist_date, bars[s].exit_price) for s in account.positions}
        marks = {s:getattr(bars[s], price_field) for s in account.positions}
        return apply_actions(account, rates, marks, day)
    accrued = actions("pre_d1", "d1_open", d1)
    events = []
    sold = set()
    sell_blocked = 0
    buy_value = sell_value = costs = 0.
    for s in sell:
        b = bars[s]
        if s not in account.positions:
            sold.add(s)  # vacant after compulsory redemption, without using proceeds before month-end
            continue
        qty = account.positions[s]
        price, flow, cost = _ticket(qty, b.d1_open, False, d1, BASE)
        if not b.sellable or (b.d1_lower is not None and price < b.d1_lower - 1e-9) or account.cash + flow < 0:
            sell_blocked += 1
            continue
        sold.add(s)
        del account.positions[s]
        account.cash += flow
        sell_value += qty*price
        costs += cost
        events.append(dict(day=d1, side="sell", symbol=s, shares=qty, limit="", fill=price, cost=cost))
    vacancies = 10 - len(account.positions)
    budget = min(previous / 10, account.cash / vacancies) if vacancies else 0.
    frozen = [(s, *_frozen_order(budget, bars[s], BASE)) for old, s in orders if old is None or old in sold]
    accrued += actions("d1_d2", "d2_open", d2)
    no_lot = blocked = over_limit = bought = 0
    for s, qty, limit in frozen:
        b = bars[s]
        if qty == 0:
            no_lot += 1
            continue
        if not b.buyable or b.ended(d2):
            blocked += 1
            continue
        price, flow, cost = _ticket(qty, b.d2_open, True, d2, BASE)
        if price > min(limit, b.d2_upper if b.d2_upper is not None else limit) + 1e-9:
            over_limit += 1
            continue
        if account.cash + flow < -1e-7 or s in account.positions or len(account.positions) >= 10:
            raise ValueError("Frozen buy plan exceeded the funded cash or stock slots")
        account.cash += flow
        account.positions[s] = qty
        buy_value += qty*price
        costs += cost
        bought += 1
        events.append(dict(day=d2, side="buy", symbol=s, shares=qty, limit=limit, fill=price, cost=cost))
    end = next(iter(ends.values()))["month_end_date"]
    rates = {s:(ends[s]["d2_to_monthend_factor"], ends[s]["d2_to_monthend_cash"],
                bars[s].delist_date, bars[s].exit_price) for s in account.positions}
    marks = {s:ends[s]["month_end_close"] for s in account.positions}
    accrued += apply_actions(account, rates, marks, end)
    account.cash += accrued
    account.last_marks = {s:float(marks[s]) for s in account.positions}
    account.nav = account.cash + sum(qty * account.last_marks[s] for s, qty in account.positions.items())
    account.last_date = end
    return dict(month=end[:7], date=end, nav=account.nav, monthly_return=account.nav/previous-1,
                cash=account.cash, cash_weight=account.cash/account.nav, holdings=len(account.positions),
                buy_value=buy_value, sell_value=sell_value, cost=costs, turnover=(buy_value+sell_value)/(2*previous),
                accrued_cash=accrued, intended_sells=len(sell), blocked_sells=sell_blocked,
                candidates=len(frozen), no_lot=no_lot, blocked_buys=blocked, over_limit=over_limit,
                filled_buys=bought, forecast_pairs=len(choices), forecast_holds=sum(p>0 for _,_,p in choices)), events


def etf_inputs(parquet, actions, monthly):
    import duckdb
    from benchmark.fetch_etf import cash_events
    with parquet.open("rb") as stream:
        if hashlib.file_digest(stream,"sha256").hexdigest() != "a1503d8f91ef6f47524799b7126f30a7e3cbf3f2622cd813429cb7680eb112ec":
            raise ValueError("510300 minute archive hash mismatch")
    dividends = cash_events(actions.read_bytes(), "2021-01-01", "2025-12-31")
    conn = duckdb.connect()
    try:
        quotes = conn.execute("""
            SELECT strftime(timestamp,'%Y-%m-%d') AS day,
                   arg_min(open,timestamp), arg_max(close,timestamp),
                   strftime(min(timestamp),'%H:%M'),strftime(max(timestamp),'%H:%M'),
                   arg_min(volume,timestamp),arg_max(volume,timestamp)
            FROM read_parquet(?) WHERE timestamp>='2021-01-01' AND timestamp<'2026-01-01'
            GROUP BY day ORDER BY day
        """, [str(parquet)]).fetchall()
    finally:
        conn.close()
    with monthly.open(encoding="utf-8-sig", newline="") as stream:
        references = {r["date"][:7]:r for r in csv.DictReader(stream)}
    out = {}
    for month, daily in groupby(quotes, key=lambda row:row[0][:7]):
        bars = list(daily)
        d1, d2, end = bars[0], bars[1], bars[-1]
        if d1[4] != "15:00" or d2[3] != "09:30" or end[4] != "15:00" or min(d1[6],d2[5],end[6])<=0:
            raise ValueError(f"Missing ETF trading bar in {month}")
        if d1[0]!=references[month]["date"] or end[0]!=references[month]["mark_date"]:
            raise ValueError("ETF month differs from original benchmark calendar")
        ex = [(day,float(amount),pay) for day,(amount,pay) in dividends.items() if day[:7]==month]
        if any(day<=d2[0] or pay>end[0] for day, amount, pay in ex):
            raise ValueError("ETF requires an explicit earlier/late entitlement ledger")
        payout = sum(amount for _,amount,_ in ex)
        if abs(payout-float(references[month]["post_open_cash"]))>1e-7 or abs(end[2]-float(references[month]["close"]))>0.00051:
            raise ValueError("ETF dividends or month-end mark differ from the original benchmark")
        out[month] = d1[0], d2[0], end[0], d1[2], d2[1], end[2], payout
    return out


ETF_COST = replace(BASE, commission_bp=2.5, commission_floor=5., full_spread_bp=2., statutory_fees=False)


def etf_month(account, quote, reinvest, *, symbol="510300", split_numerator=1, split_denominator=1):
    """Optional end-of-period share conversion rounds up, as specified for 510500 in August 2022."""
    d1,d2,end,close1,open2,mark,per_share = quote
    previous = account.nav
    qty = 0
    limit = 0.
    wants_order = not account.positions or reinvest
    if wants_order:
        b = SimpleNamespace(d1_close=close1, between_cash=0., between_factor=1., d2_date=d2)
        qty,limit = _frozen_order(account.cash,b,ETF_COST,tick=.001)
    shares = account.positions.get(symbol,0)
    bought = over = 0
    amount = cost = 0.
    if qty:
        price,flow,order_cost = _ticket(qty,open2,True,d2,ETF_COST)
        if price <= limit+1e-9:
            shares += qty
            amount, cost, bought = qty*price, order_cost, 1
            account.positions[symbol] = shares
            account.cash += flow
        else:
            over = 1
    accrued = shares*per_share
    if split_numerator != split_denominator and shares:
        if min(split_numerator,split_denominator) <= 0 or not all(isinstance(n,int) for n in (split_numerator,split_denominator)):
            raise ValueError("Expected positive integer share conversion terms")
        if per_share:
            raise ValueError("A distribution in the conversion month requires event order and units")
        shares = (shares*split_numerator+split_denominator-1)//split_denominator
        account.positions[symbol] = shares
    account.cash += accrued
    account.nav = account.cash + shares*mark
    return dict(month=end[:7],date=end,nav=account.nav,monthly_return=account.nav/previous-1,
                cash=account.cash,cash_weight=account.cash/account.nav,holdings=int(bool(shares)),
                buy_value=amount,sell_value=0.,cost=cost,turnover=amount/(2*previous),
                accrued_cash=accrued,intended_sells=0,blocked_sells=0,candidates=int(wants_order),
                no_lot=int(wants_order and qty==0),blocked_buys=0,over_limit=over,filled_buys=bought,
                forecast_pairs=0,forecast_holds=0)


def month_groups(stream):
    rows = (r for r in csv.DictReader(stream) if "2021" <= r["d1_date"][:4] <= "2025")
    for day, records in groupby(rows,key=lambda r:r["d1_date"]):
        yield day,{r["symbol"]:r for r in records}


def run(panel, endpoints, model, etf_prices, etf_actions, etf_panel, out):
    forecast = frozen_forecaster(model)
    etf = etf_inputs(etf_prices,etf_actions,etf_panel)
    accounts = {(p,c,k):Account(c) for p in ("300","500") for c in CAPITALS for k in ("K10","K20","model")}
    funds = {(c,k):Account(c) for c in CAPITALS for k in ("ETF_cash","ETF_reinvest")}
    paths, tickets = [],[]
    with ExitStack() as stack:
        files = [stack.enter_context(gzip.open(f,"rt",encoding="utf-8-sig",newline="")) for f in (panel,endpoints)]
        for (day,quotes),(other,ends) in zip(*(month_groups(f) for f in files),strict=True):
            if day!=other or day[:7] not in etf or etf[day[:7]][:3]!=(day,next(iter(quotes.values()))["d2_date"],next(iter(ends.values()))["month_end_date"]):
                raise ValueError("Stocks and ETF do not share execution and closing dates")
            for (pool,cap,k),account in accounts.items():
                tags = dict(pool=pool,capital=cap,policy=k)
                row,orders = stock_month(account,quotes,ends,pool,k,forecast)
                paths.append(tags|row)
                tickets.extend(tags|o for o in orders)
            for (cap,k),account in funds.items():
                paths.append(dict(pool="ETF",capital=cap,policy=k)|etf_month(account,etf[day[:7]], k=="ETF_reinvest"))
    grouped = defaultdict(list)
    for row in paths:
        grouped[row["pool"],row["capital"],row["policy"]].append(row)
    summaries, paired = [],[]
    for (p,c,k),rr in grouped.items():
        if len(rr)!=60 or len({r["month"] for r in rr})!=60:
            raise ValueError("Expected all 60 holdout months")
        peak,dd = c,0.
        for r in rr:
            peak = max(peak,r["nav"])
            dd = min(dd,r["nav"]/peak-1)
        summaries.append(dict(pool=p,capital=c,policy=k,terminal_nav=rr[-1]["nav"],
                              cagr=(rr[-1]["nav"]/c)**.2-1,max_monthly_drawdown=dd,
                              annual_turnover=sum(r["turnover"] for r in rr)/5,
                              mean_cash_weight=sum(r["cash_weight"] for r in rr)/60,
                              **{key:sum(r[key] for r in rr) for key in
                                 ("cost","accrued_cash","intended_sells","blocked_sells","candidates","no_lot",
                                  "blocked_buys","over_limit","filled_buys","forecast_pairs","forecast_holds")}))
        if k=="model":
            for comparator in ("K10","K20","ETF_cash","ETF_reinvest"):
                other = grouped[p if comparator.startswith("K") else "ETF",c,comparator]
                diff = [1200*(math.log1p(a["monthly_return"])-math.log1p(b["monthly_return"])) for a,b in zip(rr,other,strict=True)]
                lo,hi = interval(diff)
                paired.append(dict(pool=p,capital=c,policy=k,comparator=comparator,
                                   annual_log_diff_pp=sum(diff)/len(diff),low_pp=lo,high_pp=hi))
    out.mkdir(parents=True,exist_ok=True)
    for name,rows in (("monthly",paths),("trades",tickets),("summary",summaries),("contrasts",paired)):
        write_table(out/f"portfolio_{name}.csv",rows)
    digests = {}
    for role, path in (("stock_panel",panel),("month_end_marks",endpoints),("frozen_forecast",model),
                       ("etf_distribution_html",etf_actions),("etf_monthly_panel",etf_panel)):
        with path.open("rb") as stream:
            digests[role] = hashlib.file_digest(stream,"sha256").hexdigest()
    digests["etf_minute_bars"] = "a1503d8f91ef6f47524799b7126f30a7e3cbf3f2622cd813429cb7680eb112ec"
    (out/"portfolio_run.json").write_text(json.dumps(dict(first_month="2021-01",last_month="2025-12",
                                                          holding_months=60,inputs_sha256=digests),indent=2)+"\n",
                                          encoding="utf-8")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--panel",type=Path,default=Path("v2/data/generated/panel.csv.gz"))
    parser.add_argument("--endpoints",type=Path,default=Path("v2/data/generated/monthend_marks.csv.gz"))
    parser.add_argument("--model",type=Path,default=Path("v2/results/model.json"))
    parser.add_argument("--etf-prices",type=Path,required=True)
    parser.add_argument("--etf-actions",type=Path,required=True)
    parser.add_argument("--etf-panel",type=Path,default=Path("benchmark/local/etf_monthly.csv"))
    parser.add_argument("--out",type=Path,default=Path("v2/results"))
    run(**vars(parser.parse_args()))

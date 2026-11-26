"""Monthly cash and share ledger for Shanghai/Shenzhen main-board A shares."""

from __future__ import annotations

import csv
import math
from dataclasses import dataclass
from datetime import date as Date
from functools import lru_cache
from itertools import groupby
from pathlib import Path
from statistics import fmean


@dataclass(frozen=True)
class Costs:
    """Full quoted spread and all-in brokerage commission, expressed in basis points."""

    commission_bps: float = 2.5
    minimum_commission: float = 5.0
    spread_bps: float = 10.0
    etf_commission_bps: float = 2.5
    etf_minimum_commission: float = 5.0
    etf_spread_bps: float = 2.0

    def __post_init__(self):
        if any(not math.isfinite(x) or x < 0 for x in vars(self).values()):
            raise ValueError("Costs must be finite and nonnegative")
        if max(self.spread_bps, self.etf_spread_bps) >= 20000:
            raise ValueError("Spread would imply a nonpositive bid")


@lru_cache(maxsize=4096)
def stock_rates(day: str):
    """Return sell-side stamp duty and two-sided transfer fee as decimal rates."""
    if day < "2015-08-01":
        raise ValueError("Stock fee schedule starts 2015-08-01")
    return (0.001 if day < "2023-08-28" else 0.0005,
            0.00002 if day < "2022-04-29" else 0.00001)


def _number(value, name, minimum=0.0):
    result = float(value)
    if not math.isfinite(result) or result < minimum:
        raise ValueError(f"Invalid {name}: {value!r}")
    return result


def _integer(value, name):
    result = _number(value, name, 1)
    if not result.is_integer():
        raise ValueError(f"{name} must be a positive integer")
    return int(result)


def _flag(value):
    word = str(value).strip().lower()
    if word in {"true", "1", "1.0"}:
        return True
    if word in {"false", "0", "0.0"}:
        return False
    raise ValueError(f"Invalid execution flag: {value!r}")


@dataclass(frozen=True, slots=True)
class Bar:
    symbol: str
    rank: int | None
    open: float
    close: float
    can_buy: bool
    can_sell: bool
    lot_size: int
    open_share_factor: float
    pre_open_cash: float
    end_share_factor: float
    post_open_cash: float
    exit_cash: float | None

    @classmethod
    def parse(cls, row):
        def field(name, default=None):
            value = row.get(name)
            return default if value is None or value == "" else value

        symbol = str(row["symbol"]).strip()
        if not symbol:
            raise ValueError("Empty security identifier")
        rank = field("rank")
        exit_price = field("exit_cash")
        bar = cls(
            symbol, _integer(rank, "rank") if rank is not None else None,
            _number(row["open"], "open"), _number(row["close"], "close"),
            _flag(row["can_buy"]), _flag(row["can_sell"]),
            _integer(field("lot_size", 100), "lot_size"),
            _number(field("open_share_factor", 1), "open_share_factor"),
            _number(field("pre_open_cash", 0), "pre_open_cash"),
            _number(field("end_share_factor", 1), "end_share_factor"),
            _number(field("post_open_cash", 0), "post_open_cash"),
            _number(exit_price, "exit_cash") if exit_price is not None else None,
        )
        if min(bar.open, bar.open_share_factor, bar.end_share_factor) <= 0:
            raise ValueError("Execution reference and share factors must be positive")
        if bar.close <= 0 and bar.exit_cash is None:
            raise ValueError("Closing mark must be positive for continuing listings")
        return bar


@dataclass(frozen=True)
class Month:
    day: str
    quotes: dict[str, Bar]
    candidates: tuple[Bar, ...]


@dataclass(frozen=True)
class Panel:
    by_type: dict[str, tuple[Month, ...]]


def prepare_panel(rows) -> Panel:
    """Validate observations once. Accept iterable of mappings, DataFrame, or CSV path."""
    if isinstance(rows, Panel):
        return rows
    if isinstance(rows, (str, Path)):
        with open(rows, encoding="utf-8-sig", newline="") as stream:
            return prepare_panel(csv.DictReader(stream))
    if hasattr(rows, "to_dict"):
        rows = rows.where(rows.notna(), None).astype(object)
        rows = rows.where(rows.notna(), None).to_dict("records")

    groups = {}
    for row in rows:
        day = str(row["date"])[:10]
        asset = row.get("asset_type") or "stock"
        if asset not in {"stock", "etf"}:
            raise ValueError(f"Unknown asset_type: {asset!r}")
        group = groups.setdefault((asset, day), {})
        try:
            bar = Bar.parse(row)
        except (KeyError, ValueError, TypeError) as error:
            raise ValueError(f"{day} {row.get('symbol')}: {error}") from error
        if bar.symbol in group:
            raise ValueError(f"Duplicate security {bar.symbol} on {day}")
        group[bar.symbol] = bar
    by_type = {}
    for asset, keys in groupby(sorted(groups), key=lambda key: key[0]):
        months = []
        last_month = None
        etf_symbols = set()
        for _, day in keys:
            date = Date.fromisoformat(day)
            month_id = date.year * 12 + date.month
            if last_month is not None and month_id != last_month + 1:
                raise ValueError(f"Missing month or multiple execution dates in {asset} panel at {day}")
            last_month = month_id
            quotes = groups[(asset, day)]
            if asset == "stock":
                ranks = [bar.rank for bar in quotes.values() if bar.rank is not None]
                if len(ranks) != len(set(ranks)):
                    raise ValueError(f"Rank ties on {day}; assign unique ranks using symbol tie-break")
                candidates = sorted((b for b in quotes.values() if b.rank is not None and b.rank <= 10),
                                    key=lambda b: b.rank)
                stock_rates(day)
            else:
                etf_symbols.update(quotes)
                if len(etf_symbols) != 1:
                    raise ValueError("ETF comparison requires one fixed fund")
                candidates = list(quotes.values())
            months.append(Month(day, quotes, tuple(candidates)))
        by_type[asset] = tuple(months)
    return Panel(by_type)


def _ticket(bar, qty, side, day, asset, costs):
    if asset == "etf":
        spread, commission_rate, minimum = (costs.etf_spread_bps, costs.etf_commission_bps,
                                            costs.etf_minimum_commission)
        tax, transfer = 0.0, 0.0
    else:
        spread, commission_rate, minimum = costs.spread_bps, costs.commission_bps, costs.minimum_commission
        tax, transfer = stock_rates(day)
    sign = 1 if side == "buy" else -1
    price = bar.open * (1 + sign * spread / 20000)
    value = qty * price
    commission = max(minimum, value * commission_rate / 10000)
    stamp = value * tax if side == "sell" else 0.0
    transfer_fee = value * transfer
    spread_cost = qty * abs(price - bar.open)
    explicit = commission + stamp + transfer_fee
    return dict(date=day, symbol=bar.symbol, side=side, shares=qty, reference_price=bar.open,
                price=price, value=value, commission=commission, stamp_duty=stamp,
                transfer_fee=transfer_fee, spread_cost=spread_cost, execution_cost=spread_cost + explicit,
                cash_flow=-sign * value - explicit)


def _affordable_buy(bar, budget, day, asset, costs):
    unit = _ticket(bar, bar.lot_size, "buy", day, asset, costs)
    rate = costs.etf_commission_bps if asset == "etf" else costs.commission_bps
    minimum = costs.etf_minimum_commission if asset == "etf" else costs.minimum_commission
    subtotal = unit["value"] + unit["transfer_fee"]
    # Both inequalities must hold because commission = max(fixed floor, rate * value).
    lots = math.floor(min((budget - minimum) / subtotal,
                          budget / (subtotal + rate / 10000 * unit["value"])) + 1e-12)
    return _ticket(bar, lots * bar.lot_size, "buy", day, asset, costs) if lots > 0 else None


def _corporate_actions(positions, quotes, when, fractional_entitlement):
    cash = cash_in_lieu = 0.0
    for symbol, qty in list(positions.items()):
        bar = quotes[symbol]
        if when == "open":
            factor, dividend = bar.open_share_factor, bar.pre_open_cash
        else:
            factor, dividend = bar.end_share_factor, bar.post_open_cash
        if factor != 1:
            new_qty = qty * factor
            if abs(new_qty - round(new_qty)) > 1e-7:
                if fractional_entitlement == "reject":
                    raise ValueError(f"{symbol}: fractional entitlement needs explicit rounding/cash-in-lieu data")
                # A counterfactual single-share ledger may create fractions. Realizing only the
                # fractional entitlement at the available period mark keeps the ledger self-financing.
                price = bar.open if when == "open" else bar.close
                cash_in_lieu += (new_qty - math.floor(new_qty)) * price
                new_qty = math.floor(new_qty)
            if new_qty < 0.5:
                del positions[symbol]
            else:
                positions[symbol] = round(new_qty)
        cash += qty * dividend
    return cash, cash_in_lieu


def run_backtest(rows, initial_cash, sell_rank=20, asset_type="stock", costs=None, *,
                 etf_reinvest_cash=False, fractional_entitlement="reject"):
    """Simulate a portfolio from cash, without selling on the final valuation date."""
    initial_cash = _number(initial_cash, "initial_cash", 1e-9)
    sell_rank = _integer(sell_rank, "sell_rank")
    if sell_rank < 10:
        raise ValueError("sell_rank must be at least 10")
    if etf_reinvest_cash and asset_type != "etf":
        raise ValueError("etf_reinvest_cash applies only to the ETF benchmark")
    if fractional_entitlement not in {"reject", "cash_in_lieu"}:
        raise ValueError("fractional_entitlement must be 'reject' or 'cash_in_lieu'")
    costs = costs or Costs()
    months = prepare_panel(rows).by_type.get(asset_type)
    if not months:
        raise ValueError(f"No observations for {asset_type!r}")
    slots = 1 if asset_type == "etf" else 10
    cash = previous_nav = peak_nav = initial_cash
    positions = {}
    path, trades, actions, snapshots = [], [], [], []
    expense_keys = ("commission", "stamp_duty", "transfer_fee", "spread_cost", "execution_cost")

    for month in months:
        day, quotes = month.day, month.quotes
        if missing := set(positions).difference(quotes):
            raise ValueError(f"{day}: missing held security {sorted(missing)}; supply marks or an explicit exit")
        opening_income, opening_fraction = _corporate_actions(positions, quotes, "open", fractional_entitlement)
        cash += opening_income + opening_fraction
        first_trade = len(trades)
        blocked_sells = 0
        opening_nav = cash + sum(qty * quotes[s].open for s, qty in positions.items())
        for symbol, qty in sorted(positions.items()):
            bar = quotes[symbol]
            if asset_type == "stock" and (bar.rank is None or bar.rank > sell_rank):
                if not bar.can_sell:
                    blocked_sells += 1
                    continue
                trade = _ticket(bar, qty, "sell", day, asset_type, costs)
                if cash + trade["cash_flow"] < -1e-8:
                    blocked_sells += 1
                    continue
                cash += trade["cash_flow"]
                trades.append(trade)
                del positions[symbol]

        vacancies = slots - len(positions)
        if etf_reinvest_cash and not vacancies:
            # Only cash already available at this opening can fund a new ETF ticket.
            bar = month.candidates[0]
            trade = _affordable_buy(bar, cash, day, asset_type, costs) if bar.can_buy else None
            if trade:
                positions[bar.symbol] += trade["shares"]
                cash += trade["cash_flow"]
                trades.append(trade)
        elif vacancies:
            # A failed order leaves its slot in cash. Do not lever up remaining names.
            budget = min(opening_nav / slots, cash / vacancies)
            for bar in month.candidates:
                if len(positions) == slots:
                    break
                if bar.symbol in positions or not bar.can_buy:
                    continue
                trade = _affordable_buy(bar, min(cash, budget), day, asset_type, costs)
                if trade:
                    positions[bar.symbol] = trade["shares"]
                    cash += trade["cash_flow"]
                    trades.append(trade)
        post_income, closing_fraction = _corporate_actions(positions, quotes, "close", fractional_entitlement)
        cash += post_income + closing_fraction
        for symbol, qty in list(positions.items()):
            bar = quotes[symbol]
            if bar.exit_cash is not None:
                proceeds = qty * bar.exit_cash
                cash += proceeds
                del positions[symbol]
                actions.append(dict(date=day, symbol=symbol, action="exit", shares=qty,
                                    exit_cash=bar.exit_cash, proceeds=proceeds))
        nav = cash + sum(qty * quotes[s].close for s, qty in positions.items())
        for symbol, qty in sorted(positions.items()):
            value = qty * quotes[symbol].close
            snapshots.append(dict(date=day, symbol=symbol, shares=qty, market_value=value,
                                  weight=value / nav if nav else 0.0))
        peak_nav = max(peak_nav, nav)
        period = trades[first_trade:]
        buy = sum(t["value"] for t in period if t["side"] == "buy")
        sell = sum(t["value"] for t in period if t["side"] == "sell")
        totals = {key: sum(t[key] for t in period) for key in expense_keys}
        if cash < -1e-6:
            raise ValueError(f"{day}: negative cash balance {cash}; verify corporate actions or low-value disposals")
        path.append(dict(date=day, nav=nav, cash=cash, cash_weight=cash / nav if nav else 0.0,
                         holdings=len(positions), monthly_return=nav / previous_nav - 1 if previous_nav else 0.0,
                         drawdown=nav / peak_nav - 1, buy_value=buy, sell_value=sell,
                         turnover=(buy + sell) / (2 * previous_nav) if previous_nav else 0.0,
                         unfilled_slots=slots - len(positions), blocked_sells=blocked_sells,
                         distribution_cash=opening_income + post_income,
                         fractional_cash=opening_fraction + closing_fraction, **totals))
        previous_nav = nav
    n = len(path)
    sums = {key: sum(p[key] for p in path) for key in (*expense_keys, "buy_value", "sell_value")}
    summary = dict(initial_cash=initial_cash, months=n, terminal_nav=previous_nav,
                   cagr=(previous_nav / initial_cash) ** (12 / n) - 1,
                   max_drawdown=min(p["drawdown"] for p in path), mean_cash_weight=fmean(p["cash_weight"] for p in path),
                   mean_holdings=fmean(p["holdings"] for p in path),
                   annualized_turnover=12 * fmean(p["turnover"] for p in path), **sums)
    return dict(path=path, trades=trades, actions=actions, snapshots=snapshots, summary=summary)

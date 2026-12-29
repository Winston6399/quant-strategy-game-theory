"""One independent, self-financing decision per old/new stock pair.

The signal-close slot owns old shares and residual cash. D1 sell proceeds can fund a
D2 opening buy whose quantity and maximum price are fixed before the D2 auction.
Corporate-action cash is an end-of-horizon receivable, including cash for fractional
share entitlements. Both branches are valued at the following month's first open.
"""

from dataclasses import dataclass, replace
from math import floor, isfinite

from engine import Costs, stock_rates


@dataclass(frozen=True, slots=True)
class Scenario:
    name: str = "base"
    limit_premium: float = 0.02
    lot_size: int = 100
    commission_bp: float = Costs().commission_bps
    commission_floor: float = Costs().minimum_commission
    full_spread_bp: float = Costs().spread_bps
    statutory_fees: bool = True

    def __post_init__(self):
        if type(self.lot_size) is not int or self.lot_size < 1:
            raise ValueError("lot_size must be a positive integer")
        amounts = (self.limit_premium, self.commission_bp, self.commission_floor, self.full_spread_bp)
        if any(not isfinite(x) or x < 0 for x in amounts) or self.full_spread_bp >= 20000:
            raise ValueError("Invalid limit premium, fee or spread")


BASE = Scenario()
SCENARIOS = {s.name: s for s in (
    BASE, replace(BASE, name="limit3", limit_premium=0.03), replace(BASE, name="limit5", limit_premium=0.05),
    replace(BASE, name="no_minimum", commission_floor=0),
    replace(BASE, name="unit_lot", lot_size=1), replace(BASE, name="no_minimum_unit_lot", lot_size=1, commission_floor=0),
    replace(BASE, name="zero_cost", commission_bp=0, commission_floor=0, full_spread_bp=0, statutory_fees=False),
)}


def _num(value):
    result = float(value)
    if not isfinite(result) or result < 0:
        raise ValueError(f"Expected finite nonnegative value; got {value!r}")
    return result


def _optional_num(value):
    return None if value is None or value == "" else _num(value)


def _flag(value):
    if value in (True, 1, "1", "true", "True"):
        return True
    if value in (False, 0, "0", "false", "False"):
        return False
    raise ValueError(f"Unrecognized trading flag {value!r}")


@dataclass(frozen=True, slots=True)
class SecurityMonth:
    symbol: str
    signal_date: str
    d1_date: str
    d2_date: str
    next_d1_date: str
    signal_close: float
    d1_open: float
    d1_close: float
    d2_open: float
    next_d1_open: float
    sellable: bool
    buyable: bool
    d1_lower: float | None
    d2_upper: float | None
    pre_factor: float
    pre_cash: float
    between_factor: float
    between_cash: float
    final_factor: float
    final_cash: float
    delist_date: str
    exit_price: float | None

    def ended(self, day):
        return bool(self.delist_date and self.delist_date <= day)

    def mark(self, day, quote):
        if self.ended(day):
            if self.exit_price is None:
                raise ValueError(f"Missing terminal recovery for {self.symbol}")
            return self.exit_price
        if quote <= 0:
            raise ValueError(f"Missing positive mark for continuing security {self.symbol} at {day}")
        return quote


def prepare_security(row):
    """Accept a raw panel record or an already validated security/month."""
    if isinstance(row, SecurityMonth):
        return row
    days = tuple(str(row[key]) for key in ("signal_date", "d1_date", "d2_date", "next_d1_date"))
    if not days[0] < days[1] < days[2] < days[3]:
        raise ValueError(f"Invalid sequence of signal and execution dates: {days}")
    terms = [_num(row[key]) for key in ("pre_d1_factor", "pre_d1_cash", "d1_d2_factor",
                                        "d1_d2_cash", "d2_next_factor", "d2_next_cash")]
    if min(terms[::2]) <= 0:
        raise ValueError("Share adjustment factors must be positive")
    prices = [_num(row[key]) for key in ("signal_close", "d1_open", "d1_close", "d2_open", "next_d1_open")]
    if not prices[0]:
        raise ValueError("Missing signal-date price")
    return SecurityMonth(
        str(row["symbol"]), *days, *prices,
        _flag(row["d1_traded"]) and _flag(row["d1_can_sell"]),
        _flag(row["d2_traded"]) and _flag(row["d2_can_buy"]),
        _optional_num(row.get("d1_down_limit")), _optional_num(row.get("d2_up_limit")),
        *terms, str(row.get("delist_date") or ""), _optional_num(row.get("exit_price")),
    )


def _entitlements(shares, factor, cash_per_old_share, mark):
    new = shares * factor
    whole = round(new) if abs(new - round(new)) <= 1e-8 else floor(new)
    fraction_cash = max(0.0, new - whole) * mark
    return whole, shares * cash_per_old_share + fraction_cash, fraction_cash


def _terminal(shares, b, start):
    """Value a holding formed just after D1 or D2; settled actions are never double counted."""
    receivable = fractional = 0.
    if start == "d1":
        d2_mark = b.mark(b.d2_date, b.d2_open)
        shares, receivable, fractional = _entitlements(shares, b.between_factor, b.between_cash, d2_mark)
        if b.ended(b.d2_date):
            return shares * d2_mark, receivable, fractional
    final_mark = b.mark(b.next_d1_date, b.next_d1_open)
    shares, final_cash, final_fraction = _entitlements(shares, b.final_factor, b.final_cash, final_mark)
    return shares * final_mark, receivable + final_cash, fractional + final_fraction


def _ticket(shares, reference_price, buy, day, scenario):
    factor = 1 + (1 if buy else -1) * scenario.full_spread_bp / 20000
    fill = reference_price * factor
    amount = shares * fill
    stamp, transfer = stock_rates(day) if scenario.statutory_fees else (0., 0.)
    fees = max(scenario.commission_floor, scenario.commission_bp / 10000 * amount)
    fees += amount * (transfer + (0 if buy else stamp))
    flow = -amount - fees if buy else amount - fees
    return fill, flow, fees + shares * abs(fill - reference_price)


def _frozen_order(cash, b, scenario, tick=0.01):
    # Corporate actions to be effective at the D2 open adjust the reference for an
    # order placed before the auction. This calculation never uses a D2 opening print.
    ex_reference = (b.d1_close - b.between_cash) / b.between_factor
    limit = floor(ex_reference * (1 + scenario.limit_premium) / tick + 1e-9) * tick
    if limit <= 0:
        return 0, 0.
    transfer = stock_rates(b.d2_date)[1] if scenario.statutory_fees else 0.
    # The limit is the maximum *fill*, so the spread is already bounded by this limit.
    lot = limit * scenario.lot_size
    lots = floor(min((cash - scenario.commission_floor) / (lot * (1 + transfer)),
                     cash / (lot * (1 + transfer + scenario.commission_bp / 10000))) + 1e-12)
    return max(0, lots) * scenario.lot_size, limit


def evaluate_switch(old, new, capital, scenario=BASE, *, buy_scenario=None):
    """Compute HOLD and SWITCH branch outcomes; differences use the initial slot as denominator."""
    a, b = prepare_security(old), prepare_security(new)
    buy_scenario = scenario if buy_scenario is None else buy_scenario
    if a.symbol == b.symbol or (a.signal_date, a.d1_date, a.d2_date, a.next_d1_date) != (
        b.signal_date, b.d1_date, b.d2_date, b.next_d1_date
    ):
        raise ValueError("A decision requires distinct securities on the same event calendar")
    q = _num(capital) / 10
    if q <= 0:
        raise ValueError("capital must be positive")
    shares = floor(q / (a.signal_close * scenario.lot_size) + 1e-12) * scenario.lot_size
    initial_cash = q - shares * a.signal_close
    result = dict(initial_slot=q, old_shares=shares, initial_cash=initial_cash,
                  ownable=bool(shares), sell_attempted=False, sell_filled=False,
                  buy_attempted=False, buy_filled=False, ordered_shares=0, buy_limit=None,
                  old_sell_price=None, new_buy_price=None, sell_cost=0., buy_cost=0.,
                  execution_cost=0., retained_receivable=None, hold_receivable=None,
                  hold_fractional_cash=None, switch_fractional_cash=None,
                  hold_terminal_cash=None, switch_terminal_cash=None,
                  hold_position_value=None, switch_position_value=None,
                  cash_left_after_buy=None, hold_terminal=None, switch_terminal=None,
                  holding_return=None, switching_return=None, hold_advantage_bp=None,
                  switch_advantage_bp=None, status="old_unaffordable")
    if not shares:
        return result

    first_mark = a.mark(a.d1_date, a.d1_open)
    shares, first_income, first_fraction = _entitlements(shares, a.pre_factor, a.pre_cash, first_mark)
    if a.ended(a.d1_date):
        old_value, more_income, more_fraction = shares * first_mark, 0., 0.
    else:
        old_value, more_income, more_fraction = _terminal(shares, a, "d1")
    hold_income = first_income + more_income
    hold_fraction = first_fraction + more_fraction
    hold = initial_cash + old_value + hold_income
    old_exit = a.ended(a.next_d1_date)
    cash_if_held = initial_cash + (old_value if old_exit else 0.)
    marked_if_held = 0. if old_exit else old_value
    # "Terminal cash" excludes entitlement receivables; cash, receivables and marked
    # position value reconcile to terminal wealth even when a listing is extinguished.
    result.update(hold_terminal=hold, switch_terminal=hold, hold_receivable=hold_income,
                  retained_receivable=hold_income, hold_fractional_cash=hold_fraction,
                  switch_fractional_cash=hold_fraction, hold_terminal_cash=cash_if_held,
                  switch_terminal_cash=cash_if_held, hold_position_value=marked_if_held,
                  switch_position_value=marked_if_held,
                  cash_left_after_buy=initial_cash + (old_value if a.ended(a.d2_date) else 0.),
                  holding_return=hold/q-1, switching_return=hold/q-1,
                  hold_advantage_bp=0., switch_advantage_bp=0., status="sell_blocked")
    if a.ended(a.d1_date) or not shares:
        result["status"] = "exit_before_sale"
        return result
    result["sell_attempted"] = True
    if not a.sellable:
        return result
    sell_price, proceeds, sell_cost = _ticket(shares, a.d1_open, False, a.d1_date, scenario)
    cash = initial_cash + proceeds
    if cash < -1e-8 or (a.d1_lower is not None and sell_price < a.d1_lower - 1e-9):
        return result
    result.update(sell_filled=True, old_sell_price=sell_price, sell_cost=sell_cost)
    ordered, limit = _frozen_order(cash, b, buy_scenario)
    result.update(ordered_shares=ordered, buy_limit=limit, buy_attempted=ordered > 0)

    new_value, new_income, new_fraction, buy_cost = 0., 0., 0., 0.
    if not ordered:
        result["status"] = "no_affordable_buy"
    elif b.ended(b.d2_date) or not b.buyable:
        result["status"] = "buy_blocked"
    else:
        price, flow, cost = _ticket(ordered, b.d2_open, True, b.d2_date, buy_scenario)
        # Exchange guards can reject fills, but never supply information for sizing.
        permitted_price = min(limit, b.d2_upper) if b.d2_upper is not None else limit
        if price > permitted_price + 1e-9:
            result["status"] = "buy_above_limit"
        else:
            if cash + flow < -1e-7:
                raise ValueError("Pre-auction order violated its self-financing limit")
            cash += flow
            buy_cost = cost
            new_value, new_income, new_fraction = _terminal(ordered, b, "d2")
            result.update(buy_filled=True, new_buy_price=price, status="switched")
    receivable = first_income + new_income
    switched = cash + new_value + receivable
    advantage = 10000 * (switched - hold) / q
    result.update(switch_terminal=switched, buy_cost=buy_cost, execution_cost=sell_cost + buy_cost,
                  cash_left_after_buy=cash, retained_receivable=receivable,
                  switch_position_value=0. if b.ended(b.next_d1_date) else new_value,
                  switch_terminal_cash=cash + (new_value if b.ended(b.next_d1_date) else 0.),
                  switch_fractional_cash=first_fraction + new_fraction, switching_return=switched/q-1,
                  switch_advantage_bp=advantage, hold_advantage_bp=-advantage)
    return result

"""Closed-form two-ticket stock switch with a minimum commission and round-lot entry."""

from __future__ import annotations

import argparse
import csv
from dataclasses import dataclass, replace
from decimal import Decimal, ROUND_FLOOR
from pathlib import Path

from engine import Costs, stock_rates


D = Decimal
BP = D(10000)
BASE = Costs()
SIZES = (20_000, 100_000, 500_000)
GRADIENTS = (0, 1, 2, 5, 10, 25, 50, 100)


def dec(value):
    value = D(str(value))
    if not value.is_finite() or value < 0:
        raise ValueError("Parameters must be finite and nonnegative")
    return value


@dataclass(frozen=True)
class Scenario:
    name: str = "base"
    full_spread_bp: Decimal = dec(BASE.spread_bps)
    commission_bp: Decimal = dec(BASE.commission_bps)
    commission_floor_cny: Decimal = dec(BASE.minimum_commission)


def scenarios():
    base = Scenario()
    return (base, replace(base, name="spread_5bp", full_spread_bp=D(5)),
            replace(base, name="spread_20bp", full_spread_bp=D(20)),
            replace(base, name="commission_1bp", commission_bp=D(1)),
            replace(base, name="commission_5bp", commission_bp=D(5)),
            replace(base, name="no_commission_floor", commission_floor_cny=D(0)),
            replace(base, name="commission_floor_10", commission_floor_cny=D(10)))


def switch_terms(capital, scenario=Scenario(), day="2024-01-02"):
    """Equal midpoint notionals in the buy and sell tickets. No constraint on tradeable units here."""
    capital = dec(capital)
    if not capital:
        raise ValueError("Capital must be positive")
    notional = capital / 10
    spread = dec(scenario.full_spread_bp) / BP
    if spread >= 2:
        raise ValueError("Full spread must leave a positive bid")
    commission = dec(scenario.commission_bp) / BP
    floor = dec(scenario.commission_floor_cny)
    stamp, transfer = map(dec, stock_rates(day))
    ask_mult = 1 + spread / 2
    bid_value = notional * (1 - spread / 2)
    ask_value = notional * ask_mult
    buy_commission = max(floor, ask_value * commission)
    sell_commission = max(floor, bid_value * commission)
    spread_cost = notional * spread
    transfer_fee = (bid_value + ask_value) * transfer
    stamp_duty = bid_value * stamp
    total = spread_cost + buy_commission + sell_commission + transfer_fee + stamp_duty
    # For the one-lot question, the slot includes fees. Check both commission branches.
    max_value = max(D(0), min((notional - floor) / (1 + transfer),
                              notional / (1 + transfer + commission)))
    max_price = max_value / (100 * ask_mult)
    return dict(scenario=scenario.name, date=day, account_cny=capital,
                midpoint_ticket_cny=notional, full_spread_bp=scenario.full_spread_bp,
                commission_bp=scenario.commission_bp, commission_floor_cny=floor,
                buy_commission_cny=buy_commission, sell_commission_cny=sell_commission,
                spread_cny=spread_cost, stamp_duty_cny=stamp_duty,
                transfer_fee_cny=transfer_fee, switch_cost_cny=total,
                hurdle_bp=total / notional * BP,
                max_one_lot_midpoint_cny=max_price.quantize(D("0.01"), rounding=ROUND_FLOOR))


def first_strict_rank(hurdle_bp, gradient_bp, buy_rank=10):
    """First integer old rank R satisfying (R - buy_rank) * gradient_bp > hurdle_bp."""
    hurdle, gradient = dec(hurdle_bp), dec(gradient_bp)
    if int(buy_rank) != buy_rank or buy_rank < 1:
        raise ValueError("buy_rank must be a positive integer")
    if not gradient:
        return None
    return buy_rank + int(hurdle // gradient) + 1


def tables():
    hurdles, ranks = [], []
    base_by_account = {size: switch_terms(size)["hurdle_bp"] for size in SIZES}
    for scenario in scenarios():
        large_hurdle = switch_terms(max(SIZES), scenario)["hurdle_bp"]
        for size in SIZES:
            row = switch_terms(size, scenario)
            hurdle = row["hurdle_bp"]
            row["hurdle_minus_500k_same_scenario_bp"] = hurdle - large_hurdle
            row["hurdle_minus_base_same_account_bp"] = hurdle - base_by_account[size]
            hurdles.append(row)
            for slope in GRADIENTS:
                first = first_strict_rank(hurdle, slope)
                gross = (first - 10) * slope if first is not None else None
                ranks.append(dict(scenario=scenario.name, account_cny=size, buy_rank=10,
                                  holding_period_gradient_bp_per_rank=slope, hurdle_bp=hurdle,
                                  rank_11_minus_cost_bp=D(slope) - hurdle,
                                  first_old_rank_to_sell=first, gross_gain_at_first_rank_bp=gross,
                                  net_gain_at_first_rank_bp=gross - hurdle if first is not None else None,
                                  net_gain_one_rank_earlier_bp=(gross - slope) - hurdle if first is not None else None))
    return hurdles, ranks


def write_tables(output):
    output.mkdir(parents=True, exist_ok=True)
    for name, rows in zip(("hurdles.csv", "conditional_ranks.csv"), tables()):
        with (output / name).open("w", encoding="utf-8", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=rows[0].keys())
            writer.writeheader()
            for row in rows:
                writer.writerow({key: format(value.normalize(), "f") if isinstance(value, D) else value
                                 for key, value in row.items()})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parents[1] / "results")
    write_tables(parser.parse_args().output)

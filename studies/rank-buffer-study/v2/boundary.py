"""Post-hoc first-lot test. Set the budget from signal closes, then expose execution data."""
import argparse
import hashlib
import json
from math import floor
from pathlib import Path

import numpy as np
import pandas as pd

from engine import stock_rates
from v2.engine import BASE, _entitlements, _ticket, evaluate_switch, prepare_security
from v2.study import ROOT, TEST_DATES, blocks, pairs

WIDTH = 1.0  # CNY of sleeve budget on each side
LOT = BASE.lot_size


def shares_owned(q, price):
    return max(0, floor(q / (LOT * price) + 1e-12)) * LOT


def first_lot_cash(limit, day):
    gross = LOT * limit
    return gross * (1 + stock_rates(day)[1]) + max(BASE.commission_floor, gross*BASE.commission_bp/10000)


def signal_boundary(old_price, new_price, signal_day):
    """Inputs deliberately exclude execution prices, flags and terminal fields."""
    limit = floor(new_price * (1+BASE.limit_premium)*100 + 1e-9)/100
    need = first_lot_cash(limit, signal_day)
    stamp, transfer = stock_rates(signal_day)
    half = BASE.full_spread_bp / 20000
    rho = half + (1-half)*(stamp+transfer+BASE.commission_bp/10000)
    # For an affordable incumbent, cost <= floor commission + rho*q. This bounds
    # every possible first-lot crossing even when selling an extra lot changes the cost.
    max_q = (need + BASE.commission_floor)/(1-rho)
    roots = []
    stable_without_incumbent = need+WIDTH < LOT*old_price
    for qty in range(LOT, shares_owned(max_q, old_price)+LOT, LOT):
        _, net_sell, _ = _ticket(qty, old_price, False, signal_day, BASE)
        sell_loss = qty*old_price - net_sell
        qstar = need + sell_loss
        if shares_owned(qstar-WIDTH, old_price) != qty or shares_owned(qstar+WIDTH, old_price) != qty:
            continue
        power_lo, power_hi = qstar-WIDTH-sell_loss, qstar+WIDTH-sell_loss
        two_lots = 2*LOT*limit
        need_two = two_lots*(1+transfer)+max(BASE.commission_floor, two_lots*BASE.commission_bp/10000)
        if power_lo < need <= power_hi < need_two:
            roots.append((qstar, qty, limit, need, sell_loss))
    reason = "old_unaffordable" if stable_without_incumbent else "unstable_old_quantity"
    return (roots[0], len(roots), "eligible") if roots else (None, 0, reason)


def ledger_pair(old, new, center):
    q, shares, limit, need, signal_loss = center
    a, b = prepare_security(old), prepare_security(new)
    low = evaluate_switch(a, b, 10*(q-WIDTH))
    high = evaluate_switch(a, b, 10*(q+WIDTH))
    if low["old_shares"] != shares or high["old_shares"] != shares:
        raise ValueError("Incumbent sizing inconsistent with signal-only test")
    if low["sell_filled"] != high["sell_filled"]:
        raise ValueError("Sale feasibility differs within a pair")
    ordered_lo, ordered_hi = low["ordered_shares"], high["ordered_shares"]
    filled_lo = ordered_lo if low["buy_filled"] else 0
    filled_hi = ordered_hi if high["buy_filled"] else 0
    fill_cross = filled_lo == 0 and filled_hi == LOT
    order_cross = ordered_lo == 0 and ordered_hi == LOT
    shift = limit_shift = sale_shift = None
    if low["sell_filled"]:
        sold, _, _ = _entitlements(shares, a.pre_factor, a.pre_cash, a.d1_open)
        _, proceeds, _ = _ticket(sold, a.d1_open, False, a.d1_date, BASE)
        limit_shift = first_lot_cash(low["buy_limit"], b.d2_date)-need
        sale_shift = shares*a.signal_close-proceeds-signal_loss
        shift = limit_shift+sale_shift
        if ((q-WIDTH >= q+shift-1e-8) != bool(ordered_lo)
                or (q+WIDTH >= q+shift-1e-8) != bool(ordered_hi)):
            raise ValueError("Realized affordability residual fails to reproduce order")
    if not low["sell_filled"]:
        status = "sale_unavailable"
    elif fill_cross:
        status = "crossed_and_filled"
    elif order_cross:
        status = high["status"]
    elif ordered_lo == ordered_hi == 0:
        status = "both_below_actual_order_threshold"
    elif ordered_lo == ordered_hi:
        status = "both_above_actual_order_threshold"
    else:
        status = "other_quantity_change"
    ylo, yhi = low["hold_advantage_bp"], high["hold_advantage_bp"]
    change_cny = (high["hold_terminal"]-high["switch_terminal"]) - (low["hold_terminal"]-low["switch_terminal"])
    if filled_lo == filled_hi and abs(change_cny) > 1e-7:
        raise ValueError("A common cash perturbation changed the currency payoff without changing execution")
    return dict(q_star=q, old_shares=shares, q_low=q-WIDTH, q_high=q+WIDTH, signal_limit=limit,
                signal_lot_requirement=need, signal_sale_loss=signal_loss, actual_limit=low["buy_limit"],
                buyer_requirement_shift=limit_shift, incumbent_proceeds_shortfall=sale_shift,
                actual_threshold_minus_signal=shift, sell_filled=low["sell_filled"], status_low=low["status"],
                status_high=high["status"], ordered_low=ordered_lo, ordered_high=ordered_hi,
                filled_low=filled_lo, filled_high=filled_hi, order_cross=order_cross, fill_cross=fill_cross,
                buy_filled_low=low["buy_filled"], buy_filled_high=high["buy_filled"], explanation=status,
                y_low_bp=ylo, y_high_bp=yhi, y_change_bp=yhi-ylo, abs_y_change_bp=abs(yhi-ylo),
                payoff_change_cny=change_cny, common_budget_change_bp=10000*change_cny/q,
                abs_common_budget_change_bp=10000*abs(change_cny)/q)


def event_rows(path, pool):
    # Top 20 contains all ranks required by the fixed pairing rule. Include December
    # 2020 so the January 2021 incumbents match the original panels.
    parts = []
    for chunk in pd.read_csv(path, dtype=str, keep_default_na=False, chunksize=20000):
        rank = pd.to_numeric(chunk["rank"+pool], errors="coerce")
        parts.append(chunk.loc[rank.le(20) & chunk.d1_date.between("2020-12-01","2025-12-31")])
    for _, old, new in pairs(pd.concat(parts, ignore_index=True), (pool,)):
        month = old["d1_date"][:7]
        if month not in TEST_DATES:
            continue
        center, n_roots, reason = signal_boundary(float(old["signal_close"]), float(new["signal_close"]),
                                                   old["signal_date"])
        row = dict(pool=pool, date=month, signal_date=old["signal_date"], old=old["symbol"], new=new["symbol"],
                   old_signal_close=float(old["signal_close"]), new_signal_close=float(new["signal_close"]),
                   eligible=center is not None, stable_roots=n_roots, selection=reason)
        if center is not None:
            row.update(ledger_pair(old, new, center))
        yield row


def estimates(group, idx):
    stats = []
    for field in ("order_cross", "fill_cross", "buy_filled_low", "buy_filled_high", "y_change_bp",
                  "abs_y_change_bp", "common_budget_change_bp", "abs_common_budget_change_bp"):
        x = group.assign(metric=group[field].astype(float)).groupby("date").metric.mean().reindex(TEST_DATES)
        resampled = x.to_numpy()[idx]
        counts = np.isfinite(resampled).sum(axis=1)
        means = np.nansum(resampled, axis=1)[counts>0] / counts[counts>0]
        lo, hi = np.quantile(means, [.025, .975])
        stats.append(dict(metric=field, point=x.mean(), low=lo, high=hi, valid_draws=len(means)))
    return stats


def run(primary, extension, out):
    tables, summaries, parameters = [], [], {}
    idx = blocks(6)
    for pool, path in (("500",primary), ("1000",extension)):
        with path.open("rb") as stream:
            parameters[pool+"_panel_sha256"] = hashlib.file_digest(stream,"sha256").hexdigest()
        table = pd.DataFrame(event_rows(path, pool))
        tables.append(table)
        f = table.loc[table.eligible]
        for stat in estimates(f, idx):
            summaries.append(dict(pool=pool, raw_pairs=len(table), eligible_pairs=len(f),
                                  represented_months=f.date.nunique(), **stat))
    out.mkdir(parents=True, exist_ok=True)
    pd.concat(tables, ignore_index=True).to_csv(out/"boundary_events.csv", index=False)
    pd.DataFrame(summaries).to_csv(out/"boundary_summary.csv", index=False)
    parameters.update(half_width_cny=WIDTH, months=TEST_DATES, block_length=6, draws=4000,
                      seed=20721, design="post-hoc signal-price first-lot discontinuity")
    (out/"boundary_run.json").write_text(json.dumps(parameters, indent=2)+"\n", encoding="utf8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primary", type=Path, default=ROOT/"data/generated/panel.csv.gz")
    parser.add_argument("--extension", type=Path, default=ROOT/"data/extension1000/panel.csv.gz")
    parser.add_argument("--out", type=Path, default=ROOT/"results")
    run(**vars(parser.parse_args()))

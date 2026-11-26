"""Run the fixed historical design on an execution panel and one ETF panel."""
from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import json
import math
import random
from collections import defaultdict
from contextlib import ExitStack
from dataclasses import replace
from itertools import chain
from pathlib import Path
from statistics import fmean

from engine import Costs, prepare_panel, run_backtest
from engine.backtest import Month, Panel

CAPITALS = (20_000, 100_000, 500_000)
RANKS = (10, 15, 20, 30, 40)
SCENARIOS = {
    "base": Costs(),
    "narrow_spread": Costs(spread_bps=2),
    "wide_spread": Costs(spread_bps=30),
    "no_minimum": Costs(minimum_commission=0, etf_minimum_commission=0),
    "unit_lot": Costs(),
}


def records(path, stack):
    opener = gzip.open if path.suffix == ".gz" else open
    return csv.DictReader(stack.enter_context(opener(path, "rt", newline="", encoding="utf-8-sig")))


def write_table(path, rows):
    with path.open("w", encoding="utf-8", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def choose_years(stocks, etf):
    common = set(m.day for m in stocks) & set(m.day for m in etf)
    years = defaultdict(set)
    for day in common:
        years[int(day[:4])].add(day[5:7])
    full = sorted(y for y, months in years.items() if 2016 <= y <= 2025 and len(months) == 12)
    if len(full) < 4 or full != list(range(full[0], full[-1] + 1)):
        raise ValueError(f"Need at least four consecutive complete shared years; observed {full}")
    split = len(full) // 2
    return {"train": full[:split], "test": full[split:]}


def interval(values, block=6, repetitions=4000):
    """Circular moving block percentile interval of the mean of a paired series."""
    n = len(values)
    if sum(v is not None for v in values) < 2 * block:
        return "", ""
    rng = random.Random(20721)
    draws = []
    for _ in range(repetitions):
        total = 0.
        observed = 0
        left = n
        while left:
            take = min(left, block)
            start = rng.randrange(n)
            for k in range(take):
                value = values[(start + k) % n]
                if value is not None:
                    total += value
                    observed += 1
            left -= take
        if observed:
            draws.append(total / observed)
    draws.sort()
    return draws[int(.025 * len(draws))], draws[math.ceil(.975 * len(draws)) - 1]


def unit_lots(panel):
    by_type = {}
    for asset, months in panel.by_type.items():
        changed = []
        for month in months:
            bars = {s: replace(b, lot_size=1) for s, b in month.quotes.items()}
            changed.append(Month(month.day, bars, tuple(bars[b.symbol] for b in month.candidates)))
        by_type[asset] = tuple(changed)
    return Panel(by_type)


def pair_observations(months):
    rows = []
    previous_tenth = None
    previous_top_ten = set()
    for month in months:
        by_rank = {b.rank: b for b in month.quotes.values() if b.rank in (10, 11)}
        tenth, eleventh = by_rank.get(10), by_rank.get(11)
        if tenth and eleventh and tenth.can_buy and eleventh.can_sell:
            def hold_return(bar):
                mark = bar.close if bar.exit_cash is None else bar.exit_cash
                return (mark * bar.end_share_factor + bar.post_open_cash) / bar.open - 1
            rows.append(dict(date=month.day, newcomer=tenth.symbol, incumbent=eleventh.symbol,
                             exact_10_to_11=int(previous_tenth == eleventh.symbol),
                             new_tenth_enters=int(bool(previous_top_ten) and tenth.symbol not in previous_top_ten),
                             advantage_bp=10000 * (hold_return(tenth) - hold_return(eleventh))))
        previous_tenth = tenth.symbol if tenth else None
        previous_top_ten = {b.symbol for b in month.candidates}
    return rows


def compare(paths, a, b, block=6):
    diffs = [1200 * (math.log1p(x["monthly_return"]) - math.log1p(y["monthly_return"]))
             for x, y in zip(paths[a], paths[b], strict=True)]
    low, high = interval(diffs, block=block)
    return dict(annual_log_diff_pp=fmean(diffs), low_pp=low, high_pp=high)


def run(stock_file, etf_file, out):
    out.mkdir(exist_ok=True, parents=True)
    with ExitStack() as stack:
        panel = prepare_panel(chain(records(stock_file, stack), records(etf_file, stack)))
    year_sets = choose_years(panel.by_type["stock"], panel.by_type["etf"])
    summaries, paths_table, contrasts, candidates, pair_stats, tickets = [], [], [], [], [], []
    selected = {}
    holdings = []
    attribution, alternative_blocks = [], []
    scale_effects = {}
    for split, years in year_sets.items():
        sub = Panel({kind: tuple(m for m in months if int(m.day[:4]) in years)
                     for kind, months in panel.by_type.items()})
        pairs = pair_observations(sub.by_type["stock"])
        for row in pairs:
            candidates.append(dict(split=split, **row))
        for event in ("all_executable", "exact_transition", "old_drops_and_new_enters"):
            subset = pairs if event == "all_executable" else [r for r in pairs if r["exact_10_to_11"]]
            if event == "old_drops_and_new_enters":
                subset = [r for r in subset if r["new_tenth_enters"]]
            sample = [r["advantage_bp"] for r in subset]
            by_day = {r["date"]: r["advantage_bp"] for r in subset}
            bounds = interval([by_day.get(m.day) for m in sub.by_type["stock"]])
            pair_stats.append(dict(split=split, event=event, n=len(sample),
                                   mean_bp=fmean(sample) if sample else "", low_bp=bounds[0], high_bp=bounds[1]))
        for scenario, costs in SCENARIOS.items():
            active = unit_lots(sub) if scenario == "unit_lot" else sub
            for capital in CAPITALS:
                paths, values = {}, {}
                for policy in (*RANKS, "ETF"):
                    result = run_backtest(active, capital, asset_type="etf" if policy == "ETF" else "stock",
                                          sell_rank=10 if policy == "ETF" else policy, costs=costs,
                                          fractional_entitlement="cash_in_lieu" if scenario == "unit_lot" else "reject")
                    tag = dict(split=split, scenario=scenario, capital=capital, policy=policy)
                    summaries.append(dict(**tag, **result["summary"]))
                    if scenario == "base":
                        paths_table.extend(dict(**tag, **p) for p in result["path"])
                        tickets.extend(dict(**tag, **t) for t in result["trades"])
                        if split == "test" and policy != "ETF":
                            holdings.extend(dict(**tag, **h) for h in result["snapshots"])
                    paths[policy] = result["path"]
                    values[policy] = result["summary"]["terminal_nav"]
                if split == "train":
                    selected[scenario, capital] = max(RANKS, key=values.get)
                if scenario == "base" and split == "test":
                    scale_effects[capital] = [1200 * (math.log1p(p["monthly_return"]) - math.log1p(q["monthly_return"]))
                                              for p, q in zip(paths[20], paths[10], strict=True)]
                    saved_cost = sum(p["execution_cost"] for p in paths[10]) - sum(p["execution_cost"] for p in paths[20])
                    gap = values[20] - values[10]
                    attribution.append(dict(capital=capital, net_terminal_gap_cny=gap,
                                            cost_savings_cny=saved_cost, constant_orders_rebated_gap_cny=gap-saved_cost))
                    for length in (3, 6, 12):
                        alternative_blocks.append(dict(capital=capital, months_per_block=length,
                                                       **compare(paths, 20, 10, block=length)))
                    for name, rank in [("fixed20", 20), ("train_selected", selected[scenario, capital])]:
                        for comparator in (10, "ETF"):
                            contrasts.append(dict(capital=capital, strategy=name, rank=rank, comparator=comparator,
                                                  **compare(paths, rank, comparator)))
    for name, rows in [("performance", summaries), ("monthly", paths_table), ("trades", tickets),
                       ("holdings", holdings), ("contrasts", contrasts), ("rank_pairs", candidates),
                       ("rank_pair_summary", pair_stats), ("cost_attribution", attribution),
                       ("block_sensitivity", alternative_blocks)]:
        if rows:
            write_table(out / f"{name}.csv", rows)
    write_table(out / "selection.csv", [dict(scenario=s, capital=c, training_winner=t)
                                        for (s, c), t in selected.items()])
    interactions = []
    for small, large in [(20_000, 100_000), (20_000, 500_000), (100_000, 500_000)]:
        delta = [x-y for x, y in zip(scale_effects[small], scale_effects[large], strict=True)]
        lo, hi = interval(delta)
        interactions.append(dict(small=small, large=large, annual_log_interaction_pp=fmean(delta),
                                 low_pp=lo, high_pp=hi))
    write_table(out / "scale_interaction.csv", interactions)
    provenance = dict(years=year_sets, sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                               for p in (stock_file, etf_file)})
    (out / "run.json").write_text(json.dumps(provenance, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_panel", type=Path)
    parser.add_argument("etf_panel", type=Path)
    parser.add_argument("--out", type=Path, default=Path("results"))
    args = parser.parse_args()
    run(args.stock_panel, args.etf_panel, args.out)

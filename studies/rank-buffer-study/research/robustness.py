"""Calendar-year resets and monthly reinvestment of available ETF cash."""

import argparse
from contextlib import ExitStack
from itertools import chain
from pathlib import Path

from analyze import CAPITALS, RANKS, choose_years, records, write_table
from engine import Panel, prepare_panel, run_backtest


def years_panel(panel, years):
    return Panel({kind: tuple(m for m in months if int(m.day[:4]) in years)
                  for kind, months in panel.by_type.items()})


def selected_ranks(training):
    frozen = {}
    for capital in CAPITALS:
        def training_value(rank):
            return run_backtest(training, capital, rank)["summary"]["terminal_nav"]
        # RANKS is ascending; max returns the first exact tie.
        frozen[capital] = max(RANKS, key=training_value)
    return frozen


def annual_resets(panel, test_years, frozen):
    rows = []
    for year in test_years:
        annual = years_panel(panel, (year,))
        for capital, selected in frozen.items():
            nav = {rank: run_backtest(annual, capital, rank)["summary"]["terminal_nav"]
                   for rank in sorted({10, 20, selected})}
            etf_nav = run_backtest(annual, capital, asset_type="etf")["summary"]["terminal_nav"]
            row = dict(year=year, capital=capital, train_selected_rank=selected)
            for label, value in (("rank10", nav[10]), ("rank20", nav[20]),
                                 ("selected", nav[selected]), ("etf", etf_nav)):
                row[f"{label}_terminal_nav"] = value
                row[f"{label}_return_pct"] = 100 * (value / capital - 1)
            for label in ("rank20", "selected"):
                for comparator in ("rank10", "etf"):
                    row[f"{label}_minus_{comparator}_pp"] = row[f"{label}_return_pct"] - row[f"{comparator}_return_pct"]
            rows.append(row)
    return rows


def etf_cash_comparisons(panel, test_years):
    rows = []
    periods = [("continuous", test_years)] + [("annual_reset", [year]) for year in test_years]
    for horizon, years in periods:
        block = years_panel(panel, years)
        for capital in CAPITALS:
            row = dict(horizon=horizon, start_year=years[0], end_year=years[-1], capital=capital)
            for label, reinvest in (("cash", False), ("reinvest", True)):
                r = run_backtest(block, capital, asset_type="etf", etf_reinvest_cash=reinvest)
                summary = r["summary"]
                row[f"{label}_terminal_nav"] = summary["terminal_nav"]
                row[f"{label}_cagr_pct"] = 100 * summary["cagr"]
                row[f"{label}_mean_cash_pct"] = 100 * summary["mean_cash_weight"]
                row[f"{label}_commission_cny"] = summary["commission"]
                row[f"{label}_distribution_cny"] = sum(p["distribution_cash"] for p in r["path"])
                row[f"{label}_orders"] = len(r["trades"])
            row["reinvest_minus_cash_terminal_cny"] = row["reinvest_terminal_nav"] - row["cash_terminal_nav"]
            row["reinvest_minus_cash_cagr_pp"] = row["reinvest_cagr_pct"] - row["cash_cagr_pct"]
            rows.append(row)
    return rows


def run(stock_file, etf_file, out):
    with ExitStack() as stack:
        panel = prepare_panel(chain(records(stock_file, stack), records(etf_file, stack)))
    periods = choose_years(panel.by_type["stock"], panel.by_type["etf"])
    frozen = selected_ranks(years_panel(panel, periods["train"]))
    out.mkdir(exist_ok=True, parents=True)
    write_table(out / "annual_resets.csv", annual_resets(panel, periods["test"], frozen))
    write_table(out / "etf_cash_reinvestment.csv", etf_cash_comparisons(panel, periods["test"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_panel", type=Path)
    parser.add_argument("etf_panel", type=Path)
    parser.add_argument("--out", type=Path, default=Path("results"))
    args = parser.parse_args()
    run(args.stock_panel, args.etf_panel, args.out)

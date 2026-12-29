"""Plot all ownable 20,000-yuan validation pairs on a common initial-slot denominator."""
import argparse
import csv
from math import ceil, floor, isfinite
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


HERE = Path(__file__).resolve().parent


def observations(path, pool):
    values = []
    keys = set()
    with path.open(encoding="utf-8-sig", newline="") as stream:
        for row in csv.DictReader(stream):
            if (row["pool"], row["capital"], row["scenario"]) != (pool, "20000", "base"):
                continue
            if not "2021-01" <= row["date"] <= "2025-12" or row["ownable"] != "True":
                raise ValueError("Unexpected sample dates or stock ownership")
            key = (row["date"], row["pair"])
            if key in keys:
                raise ValueError("Repeated opportunity in validation input")
            keys.add(key)
            slot = float(row["initial_slot"])
            forecast = 100 * (float(row["residual_gap"]) + float(row["initial_cash"]) / slot)
            realized = 100 * float(row["cash_left_after_buy"]) / slot
            if not all(isfinite(v) for v in (forecast, realized)) or slot != 2000:
                raise ValueError("Invalid cash or initial slot")
            values.append((forecast, realized))
    if not values:
        raise ValueError(f"Empty CSI {pool} validation sample")
    return values


def draw(results, target, qa_dir=None):
    data = {p: observations(results / name, p) for p, name in
            (("500", "forecast_events.csv"), ("1000", "transport_events.csv"))}
    matplotlib.rcParams.update({
        "font.family": "sans-serif", "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
        "font.size": 9.25, "axes.labelsize": 10,
        "legend.fontsize": 8.5, "axes.linewidth": .65, "axes.spines.top": False,
        "axes.spines.right": False, "pdf.fonttype": 42, "svg.fonttype": "none",
        "xtick.major.size": 3.4, "ytick.major.size": 3.4, "figure.facecolor": "white",
    })
    fig = plt.figure(figsize=(4.50, 4.50))
    ax = fig.add_axes([.145, .14, .79, .79])
    all_values = [v for series in data.values() for pair in series for v in pair]
    low = min(-3., floor(min(all_values)) - 2.)
    high = max(104., ceil(max(all_values)) + 2.)
    ax.set(xlim=(low, high), ylim=(low, high), aspect="equal",
           xticks=range(0, 101, 20), yticks=range(0, 101, 20),
           xlabel="Cash estimated at signal close (% of initial slot)",
           ylabel="Cash after the D2 order (% of initial slot)")
    ax.set_axisbelow(True)
    identity, = ax.plot([low, high], [low, high], color="#58626B", linewidth=1.0,
                        linestyle=(0, (3.8, 2.6)), label="Equality", zorder=1)
    handles = []
    for pool, style in (("500", dict(marker="o", s=20, color="#176A88", alpha=.75, linewidths=0)),
                        ("1000", dict(marker="D", s=25, facecolors="none", edgecolors="#A54716",
                                      linewidths=.85, alpha=.94))):
        x, y = zip(*data[pool])
        handles.append(ax.scatter(x, y, **style, label=f"CSI {pool} (n = {len(x)})", zorder=3))
    fig.legend(handles=[*handles,identity], loc="upper center", bbox_to_anchor=(.54,.998),
               ncol=3, frameon=False, columnspacing=1.05, handletextpad=.4, handlelength=1.55)
    cluster = sum(95 <= x <= 105 and 95 <= y <= 105 for series in data.values() for x,y in series)
    if cluster:
        ax.annotate(f"{cluster} pairs overlap\nnear 100% cash", xy=(98.6,99.1), xytext=(64.5,91),
                    fontsize=8.1, ha="center", va="center", color="#38424A",
                    arrowprops=dict(arrowstyle="-", color="#69747D", lw=.65, shrinkA=3, shrinkB=3))
    fig.savefig(target, format="pdf", metadata={"Title": "Forecast and realized cash after a switch attempt",
                                              "CreationDate": None, "ModDate": None})
    if qa_dir is not None:
        qa_dir.mkdir(parents=True, exist_ok=True)
        fig.savefig(qa_dir / "cash_forecast.svg", format="svg")
        fig.savefig(qa_dir / "cash_forecast.png", format="png", dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, default=HERE.parent / "results")
    parser.add_argument("--output", type=Path, default=HERE / "cash_forecast.pdf")
    parser.add_argument("--qa-dir", type=Path, help="Write auxiliary SVG and PNG previews here")
    args = parser.parse_args()
    draw(args.results, args.output, args.qa_dir)

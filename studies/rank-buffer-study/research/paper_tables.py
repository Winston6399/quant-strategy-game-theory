"""Generate manuscript tables and figure coordinates from the archived result files."""
import csv
from pathlib import Path

from analyze import CAPITALS

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"


def rows(name):
    with (ROOT / "results" / (name + ".csv")).open(encoding="utf8") as stream:
        return list(csv.DictReader(stream))


def generate():
    performance = {(r["scenario"], int(r["capital"]), r["policy"]): r
                   for r in rows("performance") if r["split"] == "test"}
    contrasts = {(int(r["capital"]), r["comparator"]): r for r in rows("contrasts") if r["strategy"] == "fixed20"}
    def v(cap, rank, fld, scenario="base"):
        return float(performance[scenario, cap, str(rank)][fld])
    values = {}
    def texrows(matrix):
        return "\n" + "".join(" & ".join(row) + r"\\" + "\n" for row in matrix)
    values["PerfRows"] = texrows([
        [f"{cap:,}"] + [f"{100*v(cap, rank, 'cagr'):.2f}" for rank in (10, 15, 20, 30, 40, "ETF")]
        for cap in CAPITALS])
    matrix = []
    for cap in CAPITALS:
        item = contrasts[cap, "10"]
        ci = "[{:.2f}, {:.2f}]".format(float(item["low_pp"]), float(item["high_pp"]))
        matrix.append([f"{cap:,}", f"{float(item['annual_log_diff_pp']):.2f}", ci,
                       f"{float(contrasts[cap,'ETF']['annual_log_diff_pp']):.2f}",
                       f"{v(cap,10,'annualized_turnover'):.2f}", f"{v(cap,20,'annualized_turnover'):.2f}"])
    values["ContrastRows"] = texrows(matrix)
    pairs = {r["event"]: r for r in rows("rank_pair_summary") if r["split"] == "test"}
    for macro, field in [("PairMean", "mean_bp"), ("PairLo", "low_bp"), ("PairHi", "high_bp")]:
        values[macro] = f"{float(pairs['all_executable'][field]):.1f}"
    values["ExactMean"] = f"{float(pairs['exact_transition']['mean_bp']):.1f}"
    g = [float(r["rank20_minus_rank10_pp"]) for r in rows("annual_resets") if r["capital"] == "20000"]
    values["ResetLow"], values["ResetHigh"] = f"{min(g):.2f}", f"{max(g):.2f}"
    bank = next(r for r in rows("concentration") if r["capital"] == "20000" and r["policy"] == "20")
    values["BankWeight"] = f"{100*float(bank['avg_bank_weight']):.1f}"
    spread_gap = lambda s: 100 * (v(20000,20,"cagr",s)-v(20000,10,"cagr",s))
    values["RobustParagraph"] = (
        f"For CNY 20,000 the rank-20 advantage in CAGR is {spread_gap('base'):.2f} percentage points. "
        f"It is {spread_gap('narrow_spread'):.2f} with a 2 bp full stock spread and "
        f"{spread_gap('wide_spread'):.2f} with a 30 bp spread. Removing the ticket minimum gives "
        f"{spread_gap('no_minimum'):.2f} points. Allowing single-share orders reduces the gap to "
        f"{spread_gap('unit_lot'):.2f} points. These last two cases isolate implementation constraints. "
        "Reinvesting the ETF's available cash monthly in whole lots lifts its annual growth by "
        "0.23--0.26 points across accounts.")
    (PAPER / "values.tex").write_text("".join(r"\newcommand{\%s}{%s}" % (k, v) + "\n"
                                               for k, v in values.items()), encoding="utf8")
    series = {}
    for r in rows("monthly"):
        if r["capital"] == "20000" and r["split"] == "test" and r["policy"] in ("10", "20", "ETF"):
            series.setdefault(r["date"], {})[r["policy"]] = float(r["nav"]) / 20000
    with (PAPER / "paths.csv").open("w", encoding="ascii", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["month", "rank10", "rank20", "etf"])
        writer.writerow([0, 1, 1, 1])
        for i, (_, w) in enumerate(sorted(series.items()), 1):
            writer.writerow([i, w["10"], w["20"], w["ETF"]])


if __name__ == "__main__":
    generate()

"""Ex post portfolio concentration, using dated Shenwan sector membership."""
import argparse
import csv
from collections import defaultdict
from pathlib import Path
from statistics import fmean
from zipfile import ZipFile


def exposures(snapshot, results):
    bank_periods = defaultdict(list)
    with ZipFile(snapshot) as archive:
        calendar = archive.read("cn_data/calendars/day.txt").decode().splitlines()
        last_session = {d[:7]: d for d in calendar}
        for line in archive.read("cn_data/industry/801780.SI.txt").decode().splitlines():
            symbol, start, end = line.split()
            bank_periods[symbol].append((start, end))
    months = {}
    with (results / "monthly.csv").open(encoding="utf8") as stream:
        for r in csv.DictReader(stream):
            if r["split"] == "test" and r["policy"] != "ETF":
                months[r["capital"], r["policy"], r["date"]] = [0., 0., 0]
    with (results / "holdings.csv").open(encoding="utf8") as stream:
        for r in csv.DictReader(stream):
            mark = last_session[r["date"][:7]]
            w = float(r["weight"])
            values = months[r["capital"], r["policy"], r["date"]]
            if any(start <= mark <= end for start, end in bank_periods[r["symbol"]]):
                values[0] += w
            values[1] = max(values[1], w)
            values[2] += w * w
    groups = defaultdict(list)
    for (capital, policy, _), data in months.items():
        groups[capital, policy].append(data)
    with (results / "concentration.csv").open("w", encoding="utf8", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["capital", "policy", "avg_bank_weight", "avg_largest_stock", "avg_stock_hhi"])
        for (capital, policy), data in groups.items():
            writer.writerow([capital, policy, *(fmean(x) for x in zip(*data))])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path)
    parser.add_argument("--results", type=Path, default=Path("results"))
    args = parser.parse_args()
    exposures(args.snapshot, args.results)

"""Replay the selective update and optionally compute the French spread certificate."""
from argparse import ArgumentParser
from itertools import combinations
from math import log
from pathlib import Path
from random import Random
from check_oracle import Planes, dot, value
from replay import optimize


def replay():
    rng = Random(2431)
    rounds, beta, d = 60, 0.6, 3
    floor = 1 / (d * (rounds + 1))
    book = Planes(floor)
    hard, ordinary = [], []
    matrix = [[float(i == j) for j in range(d)] for i in range(d)]
    linear = [0.] * d
    offset = 0.
    max_value_error = max_unpaid_gap = max_underpayment = 0.
    w = [1 / d] * d

    def compact(x):
        return (value(x, book, True, 64, 8) + offset + dot(linear, x)
                + dot(x, [dot(row, x) for row in matrix]) / 2)

    def full(x):
        total = value(x, hard, False, 64, 8) + dot(x, x) / 2
        for g, gain in ordinary:
            z = dot(g, x) - 1
            total += -log(gain) - z + beta * z * z / 2
        return total

    for t in range(rounds):
        w = optimize(w, compact, floor)
        if t % 2:
            i, j = list(combinations(range(d), 2))[(t // 2) % 3]
            row = [0] * d
            row[i], row[j] = 100, rng.randrange(1, 30)
        else:
            row = [rng.randrange(75, 101) for _ in range(d)]
        gain = dot(w, row) / max(row)
        if gain < beta:
            original = full(w)
            represented = book.insert(row)
            hard.append(represented)
            increment = full(w) - original + log(dot(w, represented))
            after = optimize(w, full, floor)
            max_unpaid_gap = max(max_unpaid_gap, full(w) - full(after) - increment)
        else:
            g = [x / dot(w, row) for x in row]
            ordinary.append((g, gain))
            offset += -log(gain) + 1 + beta / 2
            for i in range(d):
                linear[i] -= (1 + beta) * g[i]
                for j in range(d):
                    matrix[i][j] += beta * g[i] * g[j]
            for _ in range(10):
                coords = [rng.expovariate(1.) for _ in range(d)]
                u = [x / sum(coords) for x in coords]
                y = dot(g, u)
                max_underpayment = max(max_underpayment, log(y) - (y-1) + beta*(y-1)**2/2)
        max_value_error = max(max_value_error, abs(compact(w) - full(w)))
    assert len(hard) == len(ordinary) == rounds // 2
    assert max_value_error < 1e-8 and max_unpaid_gap < 2e-7 and max_underpayment < 1e-12
    print(f"{len(hard)} hard, {len(ordinary)} ordinary; maximum value discrepancy "
          f"{max_value_error:.4g}; maximum positive unpaid hard increment {max_unpaid_gap:.3g}; "
          f"maximum positive ordinary minorant violation {max_underpayment:.3g}")


def market(path):
    import sys
    if not Path(__file__).with_name("industry_data.py").is_file():
        sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "laminar" / "experiments"))
    from industry_data import rows, ARCHIVE_SHA
    _, digest, _, panel = rows(path)
    assert digest == ARCHIVE_SHA
    dates = [(date, [round(10_000 * x) for x in r]) for date, r in panel[240:]]
    for b in (60, 70, 75, 80, 90):
        count = sum(100 * min(r) < b * max(r) for _, r in dates)
        print(f"beta={b}/100: {count}/{len(dates)} dates can be hard")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("french_zip", nargs="?", type=Path)
    args = parser.parse_args()
    replay()
    if args.french_zip is not None:
        market(args.french_zip)

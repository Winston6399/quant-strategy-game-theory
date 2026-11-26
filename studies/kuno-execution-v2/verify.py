"""Reproduce the finite-horizon execution calculations with exact fractions.

Run "python verify.py" for the verification grid, or "python verify.py --help".
The implementation uses the objective's Hessian and one equality constraint.
It does not invoke the shape theorem or assume any trade signs.
"""

import argparse
from fractions import Fraction
from math import comb


def hessian(horizon, model, parameter, risk, kernel_weight=Fraction(1)):
    """Normalized by lambda; risk is R*sigma^2/lambda, with zero-based i,j."""
    if horizon < 1 or risk < 0 or not 0 <= parameter <= 1:
        raise ValueError("Require horizon >= 1, risk >= 0, and parameter in [0, 1].")
    if model not in ("transient", "permanent"):
        raise ValueError("Unknown impact model.")
    if kernel_weight < 0 or (model == "permanent" and kernel_weight != 1):
        raise ValueError("Kernel weight must be nonnegative and is only varied for transient impact.")
    matrix = []
    for i in range(horizon):
        row = []
        for j in range(horizon):
            if model == "transient":
                impact = int(i == j) + kernel_weight * parameter ** abs(i - j)
            elif i == j:
                impact = 2
            else:
                impact = 1 - parameter
            # Each post-trade inventory prior to both trades contributes once.
            row.append(Fraction(impact + risk * min(i, j)))
        matrix.append(row)
    return matrix


def eliminate(augmented):
    """Solve a square augmented system in place by rational elimination."""
    size = len(augmented)
    for col in range(size):
        pivot = next((i for i in range(col, size) if augmented[i][col]), None)
        if pivot is None:
            raise ValueError("Singular linear system.")
        augmented[col], augmented[pivot] = augmented[pivot], augmented[col]
        pivot_row = augmented[col]
        for row in augmented[col + 1:]:
            if row[col]:
                scale = row[col] / pivot_row[col]
                for j in range(col, size + 1):
                    row[j] -= scale * pivot_row[j]
    answer = [Fraction(0)] * size
    for i in reversed(range(size)):
        row = augmented[i]
        residual = row[-1] - sum(row[j] * answer[j] for j in range(i + 1, size))
        answer[i] = residual / row[i]
    return answer


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def schedule(horizon, model, parameter, risk, quantity=Fraction(1), kernel_weight=Fraction(1)):
    matrix = hessian(horizon, model, parameter, risk, kernel_weight)
    # H q - nu 1 = 0, with 1^T q = quantity.
    system = [row + [Fraction(-1), Fraction(0)] for row in matrix]
    system.append([Fraction(1)] * horizon + [Fraction(0), Fraction(quantity)])
    *trades, multiplier = eliminate(system)
    require(sum(trades) == quantity, "Total quantity residual")
    for row in matrix:
        require(sum(x * q for x, q in zip(row, trades)) == multiplier,
                "Stationarity residual")
    return trades


def even_differences(trades, order):
    """Return every centered difference of even order that fits the grid."""
    if order < 2 or order % 2:
        raise ValueError("Require positive even order.")
    weights = [(-1)**j * comb(order, j) for j in range(order + 1)]
    return [sum(weight * trades[start + j] for j, weight in enumerate(weights))
            for start in range(len(trades) - order)]


def verification_grid():
    parameters = tuple(map(Fraction, ("0", "1/4", "1/2", "3/4", "1")))
    risks = tuple(map(Fraction, ("0", "1/32", "1", "16")))
    benchmark = schedule(3, "transient", Fraction(1, 2), Fraction(1))
    require(benchmark == [Fraction(x, 231) for x in (130, 55, 46)],
            "Benchmark trades")
    require(even_differences(benchmark, 2) == [Fraction(2, 7)], "Benchmark curvature")
    require(benchmark[-1] - benchmark[-2] == Fraction(-3, 77), "Proposition 2")
    for a in parameters:
        transient_gap = a * (1 - a)
        diagonal_gap = 2 - a
        threshold = transient_gap * (diagonal_gap + transient_gap) / (
            diagonal_gap - 2 * transient_gap)
        for risk in (threshold / 2, threshold, threshold + 1):
            _, middle, last = schedule(3, "transient", a, risk)
            require((last > middle) == (risk < threshold)
                    and (last == middle) == (risk == threshold),
                    ("Three-period endpoint threshold", a, risk))
    cases = 0
    count = 0
    for horizon in range(3, 13):
        for p in parameters:
            for b in risks:
                for model in ("transient", "permanent"):
                    trades = schedule(horizon, model, p, b)
                    case = (model, horizon, p, b)
                    require(min(trades) > 0, ("Trade sign", case))
                    cases += 1
                    for order in range(2, horizon, 2):
                        values = even_differences(trades, order)
                        count += len(values)
                        flat = b == 0 and (model == "permanent" or p in (0, 1))
                        if flat:
                            require(all(v == 0 for v in values), ("Flat schedule", case, order))
                        else:
                            require(min(values) > 0, ("Strict difference sign", case, order))
                        if model == "permanent":
                            for center, value in enumerate(values, start=order // 2):
                                expected = (b / (1 + p)) ** (order // 2) * trades[center]
                                require(value == expected, ("Permanent recurrence", case))
                    if model == "transient":
                        if b == 0:
                            require(trades == trades[::-1], ("Risk-neutral symmetry", case))
                        if p in (0, 1):
                            endpoint = schedule(horizon, "permanent", 1 - p, b)
                            require(trades == endpoint, ("Endpoint equivalence", case))
                        if horizon == 3:
                            expected = (b + 2*p*(1-p)) / (b + 6 - 4*p + p*p)
                            require(even_differences(trades, 2) == [expected], ("T=3", case))
                    elif b == 0:
                        require(trades == [Fraction(1, horizon)] * horizon,
                                ("Risk-neutral uniformity", case))
    print("T=3 benchmark:", ", ".join(map(str, benchmark)))
    print("Second difference = 2/7; last trade minus penultimate trade = -3/77.")
    print(f"Passed {cases} grid cases and {count} centered even-difference checks.")
    print("T = 3,...,12; retention or reversion = 0,1/4,1/2,3/4,1; "
          "risk = 0,1/32,1,16; both models; quantity = 1.")
    extension_cases = 0
    for weight in (Fraction(1, 5), Fraction(3)):
        for horizon in (3, 5, 8, 12):
            for p in parameters[1:-1]:
                for b in (Fraction(0), Fraction(1), Fraction(16)):
                    trades = schedule(horizon, "transient", p, b, kernel_weight=weight)
                    case = (weight, horizon, p, b)
                    require(min(trades) > 0, ("Weighted-kernel trade sign", case))
                    for order in range(2, horizon, 2):
                        require(min(even_differences(trades, order)) > 0,
                                ("Weighted-kernel difference sign", case, order))
                    extension_cases += 1
    print(f"Passed {extension_cases} additional transient cases with kernel weight 1/5 or 3.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", choices=("transient", "permanent"),
                        help="Solve one instance. Omit to run the verification grid.")
    parser.add_argument("--horizon", type=int, default=3)
    parser.add_argument("--parameter", type=Fraction, default=Fraction(1, 2),
                        help="Transient retention a or permanent reversion alpha.")
    parser.add_argument("--risk", type=Fraction, default=Fraction(1),
                        help="Normalized risk R*sigma^2/lambda.")
    parser.add_argument("--quantity", type=Fraction, default=Fraction(1))
    parser.add_argument("--kernel-weight", type=Fraction, default=Fraction(1),
                        help="Transient kernel weight in I + weight * K. Kuno uses 1.")
    args = parser.parse_args()
    if args.model is None:
        verification_grid()
    else:
        trades = schedule(args.horizon, args.model, args.parameter, args.risk,
                          args.quantity, args.kernel_weight)
        print("Optimal trades:", ", ".join(map(str, trades)))
        for order in range(2, len(trades), 2):
            print(f"Order {order}:", ", ".join(map(str, even_differences(trades, order))))


if __name__ == "__main__":
    main()

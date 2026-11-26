"""Exact checks for mixtures, finite-risk witnesses, and three tent-kernel examples.

Run python verify_mixtures.py in this directory. Python standard library only.
"""

from fractions import Fraction as F
from math import comb
from random import Random

from verify import eliminate, even_differences, require


def optimal_trades(kernel, risk):
    """Eliminate the mass constraint, solve in the first T-1 trade variables."""
    n = len(kernel)
    h = [[F(kernel[abs(i-j)] + risk*min(i, j)) for j in range(n)]
         for i in range(n)]
    # Substitute q_last=1-sum(q_0,...,q_{T-2}) into the quadratic objective.
    system = [
        [h[i][j] - h[-1][j] - h[i][-1] + h[-1][-1] for j in range(n-1)]
        + [h[-1][-1] - h[i][-1]]
        for i in range(n-1)
    ]
    q = eliminate(system)
    q.append(1 - sum(q))
    gradient = [sum(v*w for v, w in zip(row, q)) for row in h]
    require(len(set(gradient)) == 1 and sum(q) == 1, "Constrained optimality")
    return q


def tent(horizon, width):
    """Autocovariance of width successive white-noise innovations, plus identity."""
    return [int(j == 0) + max(0, width-j) for j in range(horizon)]


def counterexamples():
    for k in map(F, [0, F(1, 3), 1, 2, 5, 20]):
        q = optimal_trades(tent(4, 2), k)
        den = (k+2)*(k+5)
        require(q[1] == q[2] == 1/(k+5) and q[3] == 3/den, "T=4 formulas")
        require(even_differences(q, 2)[1] == (1-k)/den, "T=4 transition")
    q = optimal_trades(tent(4, 2), 2)
    require(q == [F(i, 28) for i in (17, 4, 4, 3)], "four-trade witness")
    print("T=4, width=2, k=2: terminal curvature =", even_differences(q, 2)[-1])
    for width, numerators, den in [(2, (5, 3, 4, 3, 5), 20),
                                   (3, (7, 4, 2, 4, 7), 24)]:
        q = optimal_trades(tent(5, width), 0)
        require(q == [F(i, den) for i in numerators], "risk-neutral witness")
        curvature = even_differences(q, 2)
        fourth = even_differences(q, 4)[0]
        if width == 2:
            require(curvature[1] == F(-1, 10), "risk-neutral curvature reversal")
        else:
            require(min(curvature) > 0 and fourth == F(-1, 4), "higher-order reversal")
        print(f"T=5, width={width}, k=0: curvatures",
              ", ".join(map(str, curvature)), "and fourth difference", fourth)
    a = F(4, 5)
    b = [int(j == 0)+a**j for j in range(4)]
    risks = [0, F(33, 25), 2, 4, 5]
    gaps = []
    for k in risks:
        q = optimal_trades(b, k)
        gap = q[-1] - q[-2]
        gaps.append((gap > 0) - (gap < 0))
    require(gaps == [1, 0, -1, 0, 1], "Reentrant final-increment sign")
    print("T=4, retention=4/5: final-increment signs at 0, 33/25, 2, 4, 5 are +, 0, -, 0, +.")
    for max_order in (2, 4, 8, 16, 32):
        d = max_order+2
        b = [d, 1] + [0]*(max_order+5)
        diffs = b
        for _ in range(max_order):
            diffs = [x-y for x, y in zip(diffs, diffs[1:])]
            require(min(diffs) >= 0, "Finite-order kernel signs")
        q = optimal_trades(b[:5], 0)
        den = 5*d*d - 8*d - 1
        require(even_differences(q, 2)[1] == F(-2, den), "Finite-order obstruction")
        epsilon = F(1, 100*d**3)
        strict_kernel = [v + epsilon*F(1, 2)**n for n, v in enumerate(b)]
        differences = strict_kernel
        for order in range(max_order+1):
            require(min(differences) > 0, ("Strict kernel hierarchy", max_order, order))
            differences = [left-right for left, right in zip(differences, differences[1:])]
        perturbed = optimal_trades(strict_kernel[:5], epsilon)
        require(even_differences(perturbed, 2)[1] < 0, "Strict positive-risk obstruction")
    print("Five-trade curvature fails at orders 2, 4, 8, 16, 32, including strict perturbed cases.")


def high_risk_check():
    # For A=L B, k(q-e_0) = -A q. The Neumann-series remainder has
    # 1-norm <= ||A||_1^2/(k-||A||_1) whenever k>||A||_1.
    b = tent(7, 3)
    n = len(b)
    a = []
    for i in range(n):
        neighbours = [j for j in (i-1, i+1) if 0 <= j < n]
        a.append([len(neighbours)*b[abs(i-j)] - sum(b[abs(v-j)] for v in neighbours)
                  for j in range(n)])
    norm = max(sum(abs(x) for x in col) for col in zip(*a))
    # q_2,...,q_4 in zero-based indexing see fourth differences of b
    # commencing at lag 1. These lags avoid both boundaries.
    lag = 1
    limit = even_differences(b, 4)[lag]
    require(limit < 0, "negative fourth difference of the kernel")
    center = lag+2
    threshold = norm + comb(2, 1)*F(norm**2, -limit)
    k = threshold.numerator // threshold.denominator + 1
    q = optimal_trades(b, k)
    remainder = [k*(q[i]-int(i == 0))+a[i][0] for i in range(n)]
    bound = F(norm**2, k-norm)
    require(sum(map(abs, remainder)) <= bound, "high-risk vector remainder")
    value = even_differences(q, 2)[center-1]
    require(abs(k*value-limit) <= 2*bound and value < 0, "finite-risk certificate")
    print(f"T={n}, k={k}: explicit risk bound detects negative curvature at "
          f"trade {center+1} (kernel fourth difference {limit}).")


def hankel_is_psd(moments, shift, stride=1):
    """Test the largest available (shifted) moment matrix by Schur complements."""
    size = (len(moments)-shift-1) // (2*stride) + 1
    a = [[moments[(i+j)*stride+shift] for j in range(size)] for i in range(size)]
    for i in range(size):
        pivot = a[i][i]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(a[i][j] for j in range(i+1, size)):
                return False
            continue
        for j in range(i+1, size):
            scale = a[j][i] / pivot
            for h in range(i+1, size):
                a[j][h] -= scale*a[i][h]
    return True


def inventory_checks(schedules, risks):
    """Alternating signs of divided differences on the specified risk nodes."""
    count = 0
    for j in range(1, len(schedules[0])):
        diffs = [sum(q[j:]) for q in schedules]
        for order in range(1, len(risks)):
            diffs = [(diffs[i+1]-diffs[i]) / (risks[i+order]-risks[i])
                     for i in range(len(diffs)-1)]
            require(all((-1)**order*v > 0 for v in diffs),
                    ("Outstanding inventory across risk", j, order))
            count += len(diffs)
    return count


def mixture_trials():
    # Reproducible rational draws. Boundary atoms are allowed in addition to
    # at least one strictly interior atom. The same grid tests k=0 and k>0.
    rng = Random(20261124)
    pool = [F(i, 8) for i in range(1, 8)]
    cases = checked = hankels = log_convex = 0
    trade_hankels = trade_triples = inventory_counts = 0
    risks = tuple(map(F, [0, F(1, 5), 4, 100]))
    for n in (3, 4, 5, 8, 12, 16):
        for count in (1, 2, 4, 7):
            for _ in range(3):
                atoms = [(a, F(rng.randrange(1, 8), rng.randrange(1, 6)))
                         for a in rng.sample(pool, count)]
                instant = F(rng.randrange(1, 7), 3)
                permanent = F(rng.randrange(0, 4), 5)
                b = [instant*int(j == 0) + permanent + sum(w*a**j for a, w in atoms)
                     for j in range(n)]
                schedules = []
                for k in risks:
                    q = optimal_trades(b, k)
                    schedules.append(q)
                    require(min(q) > 0, ("Trade sign", n, atoms, k))
                    for i in range(1, n-1):
                        require(q[i]**2 <= q[i-1]*q[i+1], ("Trade log-convexity", n, i))
                        trade_triples += 1
                    for shift in (0, 1):
                        for stride in (1, 2):
                            if n >= shift+2*stride+1:
                                require(hankel_is_psd(q, shift, stride),
                                        ("Trade Hankel sign", n, atoms, k, shift, stride))
                                trade_hankels += 1
                    layers = [q]
                    for order in range(2, n, 2):
                        values = even_differences(q, order)
                        require(min(values) > 0, ("Difference sign", n, atoms, k, order))
                        layers.append(values)
                        checked += len(values)
                    for i in range(n):
                        radius = min(i, n-1-i)
                        moments = [layers[m][i-m] for m in range(radius+1)]
                        for m in range(1, radius):
                            require(moments[m]**2 <= moments[m-1]*moments[m+1],
                                    ("Moment log-convexity", n, atoms, k, i, m))
                            log_convex += 1
                        for shift in (0, 1):
                            if len(moments) >= shift + 3:
                                require(hankel_is_psd(moments, shift),
                                        ("Moment Hankel sign", n, atoms, k, i, shift))
                                hankels += 1
                    cases += 1
                inventory_counts += inventory_checks(schedules, risks)
    print(f"Passed {cases} mixture cases and {checked} strict even-difference checks.")
    print(f"Passed {log_convex} moment log-convexity and {hankels} Hankel PSD checks.")
    print(f"Passed {trade_triples} trade log-convexity, {trade_hankels} trade Hankel PSD, "
          f"and {inventory_counts} inventory divided-difference checks.")


if __name__ == "__main__":
    counterexamples()
    high_risk_check()
    mixture_trials()

"""Historical replay and comparator optimality certificate. Requires NumPy."""
import csv
import hashlib
import io
import sys
import zipfile
from pathlib import Path
import numpy as np
from check import State, basis, solve


def read_panel(path):
    archive = path.read_bytes()
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        lines = z.read("10_Industry_Portfolios.csv").decode("latin1").splitlines()
    head = next(i for i, line in enumerate(lines)
                if line.strip() == "Average Value Weighted Returns -- Monthly")
    rows, dates = [], []
    for fields in csv.reader(lines[head+2:]):
        if not fields or not fields[0].strip():
            break
        date = fields[0].strip()
        if date > "202512":
            break
        values = list(map(float, fields[1:]))
        if len(values) != 10 or any(v <= -100 or v == -99.99 for v in values):
            raise ValueError(date)
        rows.append(1+np.array(values)/100)
        dates.append(date)
    assert (dates[0], dates[-1], len(rows)) == ("192607", "202512", 1194)
    return np.array(rows), hashlib.sha256(archive).hexdigest()


def best_fixed(rows):
    n, d = rows.shape
    w = np.full(d,1/d)
    for _ in range(20000):
        gains = rows @ w
        grad = (rows/gains[:, None]).sum(axis=0)
        gap = np.max(grad) - n
        if gap < 1e-8:
            return np.log(gains).sum(), gap
        buy = np.argmax(grad)
        sell = np.argmin(np.where(w > 0, grad, np.inf))
        direction = rows[:, buy]-rows[:, sell]
        lo, hi = 0., w[sell]
        if np.sum(direction/(gains+hi*direction)) >= 0:
            step = hi
        else:
            for _ in range(56):
                mid = (lo+hi)/2
                if np.sum(direction/(gains+mid*direction)) > 0:
                    lo = mid
                else:
                    hi = mid
            step = (lo+hi)/2
        w[buy] += step
        w[sell] -= step
    raise ArithmeticError("best fixed comparator did not satisfy its certificate")


def run(path):
    rows, digest = read_panel(path)
    horizon, d = rows.shape
    state = State.initial(d)
    logwealth, gap, deviation = 0., 0., 0.
    accumulated_leverage = 0.
    accumulated_payment = 0.
    for returns in rows:
        x, v, err = solve(state, horizon)
        w = state.weights(x)
        score = (state.chart.T @ returns)/(w @ returns)
        metric = state.data(x,v)[-1]
        leverage = score @ np.linalg.solve(metric,score)
        movement = np.sqrt(leverage/(1+leverage/2)) + 4*np.sqrt(53)*leverage/13
        accumulated_leverage += leverage
        accumulated_payment += 16*np.log1p(leverage/2)-(10/11)*movement**2
        logwealth += np.log(w @ returns)
        gap = max(gap,err)
        deviation = max(deviation,np.max(abs(w-1/d)))
        expanded = state.append(x,returns/max(returns))
        origin = np.r_[v,0.]
        q = basis(expanded.data(x,origin)[3])
        state = expanded.restrict(origin,q)
    fixed, cert = best_fixed(rows)
    equal = np.log(rows.mean(axis=1)).sum()
    print(f"archive SHA-256 {digest}\n1194 months, 10 industries, 192607-202512\n"
          f"log wealth: saddle {logwealth:.9f}, equal {equal:.9f}, hindsight {fixed:.9f}\n"
          f"regret {fixed-logwealth:.9f}, comparator gap {cert:.3g}, "
          f"max saddle residual {gap:.3g}, max weight distance from 0.1 {deviation:.3g}\n"
          f"accumulated leverage {accumulated_leverage:.9f}, "
          f"exact-retention payment {accumulated_payment:.9f}")


if __name__ == "__main__":
    run(Path(sys.argv[1]))


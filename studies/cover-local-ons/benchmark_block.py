"""Numerical checks on movement of the full-history volumetric FTRL minimizer.

Requires NumPy. Run with python -B benchmark_block.py. All ratios and
leverage scores used to test the motion bound come from a direct history
scan, independent of the compression. The examples do not measure a speedup.
"""
from fractions import Fraction
from math import sqrt

import numpy as np

from moment_sketch import _moment_relation
from pair_vb import _quasi_newton


class _History:
    """Adapter for direct minimization with the existing numerical VB solver."""
    def __init__(self, rows):
        self.rows = np.asarray(rows, dtype=float)
        self.dimension = self.rows.shape[1]
        self.retained_rows = len(self.rows)
        self.floor = Fraction(8, len(rows)+16*self.dimension+7*(self.dimension-1))

    def weighted_rows(self):
        return ((r, 1.) for r in self.rows)


def minimum(rows):
    history = _History(rows)
    initial = np.full(history.dimension, 1./history.dimension)
    point, diagnostics = _quasi_newton(history, initial, 2.e-11, 300)
    if diagnostics.gap > 1.e-8:
        raise ArithmeticError(f"inaccurate numerical anchor, gap {diagnostics.gap}")
    return point


def data(rows, masses, point):
    """Direct tangent Hessian, leverage scores, potential and its gradient."""
    gains = rows @ point
    z = (rows[:, :-1]-rows[:, -1:]) / gains[:, None]
    H = z.T @ (masses[:, None]*z)
    _, logdet = np.linalg.slogdet(H)
    leverage = masses*np.einsum("ij,ij->i", z, np.linalg.solve(H, z.T).T)
    value = -masses @ np.log(gains) + 3.5*logdet
    gradient = -(masses+7.*leverage) @ z
    return H, leverage, value, gradient


def motion_check(prefix, block, rho=.5):
    d = len(prefix[0])
    old = np.vstack((np.eye(d), prefix))
    all_rows = np.vstack((old, block))
    alpha = np.r_[np.full(d, 16.), np.ones(len(prefix))]
    added = np.r_[alpha, np.ones(len(block))]
    v = minimum(prefix)
    w = minimum(np.vstack((prefix, block)))
    H, lv, _, _ = data(old, alpha, v)
    _, lw, _, _ = data(all_rows, added, w)
    u = (all_rows @ w)/(all_rows @ v)
    u0 = u[:len(alpha)]
    divergence = alpha @ ((u0-1.)**2/u0)
    rhs = (sum(1.-1./u[len(alpha):]) + 7.*lw @ (1.-1./u)
           - 7.*lv @ (u0-1.))
    K = len(block)+14*(d-1)
    radius = sqrt(K*(K+2))
    diff = w[:-1]-v[:-1]
    distance = sqrt(max(0., diff @ H @ diff))
    leverage = lv[d:]
    low = leverage <= (rho/radius)**2
    actual = np.abs(u0[d:]-1.)
    assert abs(divergence-rhs) < 1.e-8
    assert distance <= radius+1.e-9
    assert np.all(actual <= np.sqrt(leverage)*distance + 1.e-12)
    assert np.all(actual[low] <= rho+1.e-12)
    return (float(divergence), K, float(distance), radius, int(sum(low)),
            float(max(actual[low], default=0.)), float(abs(divergence-rhs)))


def centered_example():
    """Exact positive moments on centered low-leverage rows at an exact anchor."""
    d = 3
    anchor = np.full(d, 1./d)
    weak = []
    for t in range(16):
        x = Fraction(3*t+1, 10000)
        y = Fraction(t*t % 31 + 1, 10000)
        row = (1+x, 1+y, 1-x-y)
        weak.extend([row, (row[1], row[2], row[0]), (row[2], row[0], row[1])])
    strong = [np.roll([1., .04, .6], i) for i in range(d)]*4
    old = np.vstack((np.eye(d), strong, np.asarray(weak, dtype=float)))
    alpha = np.r_[np.full(d, 16.), np.ones(len(old)-d)]
    H, lv, _, grad = data(old, alpha, anchor)
    assert np.linalg.norm(grad) < 1.e-10
    # The anchor is exactly uniform by cyclic symmetry, and each weak row has
    # coordinate sum three. Hence its normalized anchor gain is exactly one.
    # On raw (peak-normalized) input the discarded baseline log gains could
    # instead be accumulated separately.
    block = [[1., .05, .1], [1., .15, .35], [1., .22, .18]]
    K = len(block)+14*(d-1)
    cutoff = (.5/sqrt(K*(K+2)))**2
    assert np.all(lv[-len(weak):] <= cutoff)
    assert np.all(lv[-len(weak):] > 0)
    w = minimum(np.vstack((old[d:], block)))
    # Degree q+2 covers log Taylor terms through q and Hessian numerators.
    q = 2
    weights = {}
    for row in weak:
        weights[row] = weights.get(row, Fraction(0))+1
        support = list(weights)
        relation = _moment_relation(support, q+2)
        if relation is not None:
            shift = min(weights[r]/c for r,c in zip(support,relation) if c > 0)
            for r,c in zip(support,relation):
                weights[r] -= shift*c
                if not weights[r]:
                    del weights[r]
    for i in range(q+3):
        for j in range(q+3-i):
            check = sum(m*r[0]**i*r[1]**j for r,m in weights.items())
            assert check == sum(r[0]**i*r[1]**j for r in weak)
    approx = np.vstack((np.eye(d), strong, np.asarray(list(weights), dtype=float), block))
    full = np.vstack((old, block))
    masses = np.r_[np.full(d,16.), np.ones(len(strong)), list(map(float,weights.values())),
                   np.ones(len(block))]
    Afull = np.r_[alpha, np.ones(len(block))]
    H1, _, P1, g1 = data(full, Afull, w)
    H2, _, P2, g2 = data(approx, masses, w)
    point_displacement = w[:-1]-anchor[:-1]
    norm_move = sqrt(point_displacement @ H @ point_displacement)
    rel_change = np.max(np.abs((old @ w)[-len(weak):]-1.))
    assert np.linalg.norm(H2-H1, 2) < 1.e-7
    assert abs(P1-P2) < 1.e-7 and np.linalg.norm(g1-g2) < 1.e-7
    return len(weak), len(weights), norm_move, rel_change, abs(P1-P2), np.linalg.norm(g1-g2)


def main():
    rng = np.random.default_rng(7719)
    d = 4
    for name in ["dense", "one-hot", "near-flat plus shocks"]:
        if name == "dense":
            rows = np.exp(-rng.uniform(0., 35., (128, d)))
        elif name == "one-hot":
            rows = np.eye(d)[np.r_[np.repeat(0, 105), 1, 2, 3, np.repeat(2,20)]]
        else:
            rows = np.vstack((1.+rng.uniform(0,1.e-4,(85,d)),
                              np.exp(-rng.uniform(0., 20., (43, d)))))
        rows /= np.max(rows, axis=1)[:,None]
        assert np.linalg.matrix_rank(rows) == d
        prefix, block = rows[:-12], rows[-12:]
        div, bound, dist, radius, count, max_ratio, residual = motion_check(prefix, block)
        print(f"{name}: div {div:.6g}/{bound}, H-distance {dist:.6g}/{radius:.6g}, "
              f"low {count}/{len(prefix)}, low max |u-1| {max_ratio:.4g}, identity error {residual:.3g}")
    a,b,move,rel,err,grad = centered_example()
    print(f"centered positive degree-4 moments: {a} low rows -> {b}, "
          f"H-distance {move:.4g}, max |u-1| {rel:.4g}, "
          f"absolute potential error {err:.3g}, gradient error {grad:.3g}")


if __name__ == "__main__":
    main()

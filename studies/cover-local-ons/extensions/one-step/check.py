"""Replay the one-step theorem on three-asset markets using Python's stdlib."""
from collections import Counter
from math import cos, log, log1p, sin, sqrt
from random import Random


LAMBDA = 4096
MU = 16
BETA = 129 / 128
UNIT = ((1., 0., 0.), (0., 1., 0.), (0., 0., 1.))


def scores(x, row):
    gain = sum(a * b for a, b in zip(x, row))
    return (row[2] - row[0]) / gain, (row[2] - row[1]) / gain


def metric_norm(v, h):
    a, c, b = h
    u, w = v
    return sqrt(max(0., a * u*u + 2*c*u*w + b*w*w))


def solve(h, v):
    a, c, b = h
    u, w = v
    det = a*b-c*c
    return (b*u-c*w)/det, (a*w-c*u)/det


def dual(v, h):
    return metric_norm(solve(h, v), h)


def fields(x, counts):
    rows = [(n, *scores(x, row)) for row, n in counts.items()]
    h = (sum(n*u*u for n, u, w in rows), sum(n*u*w for n, u, w in rows),
         sum(n*w*w for n, u, w in rows))
    grad = [0., 0.]
    for n, u, w in rows:
        p, q = solve(h, (u, w))
        weight = n * (1 + MU * (u*p+w*q))
        grad[0] += weight*u
        grad[1] += weight*w
    det = h[0]*h[2] - h[1]**2
    return h, grad, log(det)


def potential(x, counts):
    """Value from raw gains and determinants; no derivative formula used."""
    values = [sum(a*b for a, b in zip(x, row)) for row in counts]
    raw = [((row[0]-row[2])/gain, (row[1]-row[2])/gain, n)
           for (row, n), gain in zip(counts.items(), values)]
    a = sum(n*u*u for u, w, n in raw)
    b = sum(n*w*w for u, w, n in raw)
    c = sum(n*u*w for u, w, n in raw)
    return (-sum(n*log(gain) for n, gain in zip(counts.values(), values))
            + MU/2*log(a*b-c*c))


def advance(x, step):
    u, w = step
    return (x[0]+u, x[1]+w, x[2]-u-w)


def replay(name, stream):
    counts = Counter({row: LAMBDA for row in UNIT})
    x = (1/3,)*3
    max_ratio = max_det_err = max_grad_err = 0.
    min_x = 1.
    for t, row in enumerate(stream):
        h0, grad0, ld0 = fields(x, counts)
        e = dual(grad0, h0)
        s = dual(scores(x, row), h0)**2
        counts[row] += 1
        h, grad, ld = fields(x, counts)
        b = dual(grad, h)
        assert e <= 0.25 and b <= e+BETA*sqrt(s)+1e-10 and s <= 1/LAMBDA+1e-14
        max_det_err = max(max_det_err, abs((ld-ld0)-log1p(s)))
        if t == 63 or t % 3301 == 1:
            for axis in ((1., 0.), (0., 1.)):
                eps = min(x)*2e-5
                hplus = tuple(eps*v for v in axis)
                hminus = tuple(-v for v in hplus)
                numeric = (potential(advance(x,hplus),counts) -
                           potential(advance(x,hminus),counts))/(2*eps)
                analytic = sum(a*g for a,g in zip(axis, grad))
                max_grad_err = max(max_grad_err, abs(numeric-analytic)/
                                   (1+abs(numeric)+sqrt(h[0]+h[2])))
        true = tuple(-v for v in solve(h, grad))
        v = (cos(0.7*t), sin(0.7*t))
        length = b/(8*metric_norm(v,h))
        step = tuple(n+length*r for n,r in zip(true,v))
        error = tuple(s-n for s,n in zip(step,true))
        assert abs(metric_norm(error,h)-b/8) < 1e-12
        x = advance(x,step)
        assert min(x) > 0 and abs(sum(x)-1) < 1e-9
        min_x = min(min_x,min(x))
        hn, gradn, _ = fields(x, counts)
        f = dual(gradn, hn)
        if b > 1e-9:
            max_ratio = max(max_ratio, f/b)
        assert f <= b/4+1e-10
        assert 3*f*f <= e*e+s+1e-12
    assert max_det_err < 1e-11 and max_grad_err < 2e-6
    print(f"{name}: rounds={t+1}, max e_next/b={max_ratio:.6g}, "
          f"min weight={min_x:.6g}, max determinant error={max_det_err:.3g}, "
          f"max scaled finite-difference error={max_grad_err:.3g}")


if __name__ == "__main__":
    replay("three consecutive winner regimes",
           [UNIT[0]]*12000+[UNIT[1]]*2400+[UNIT[2]]*1200)
    rng = Random(47)
    crossing = []
    for t in range(192):
        row = [10**rng.uniform(-8, 0) for _ in range(3)]
        row[t % 3] = float(t % 5 != 0)
        crossing.append(tuple(row))
    replay("crossing and dense", crossing)
    replay("flat", [(1., 1., 1.)]*64)

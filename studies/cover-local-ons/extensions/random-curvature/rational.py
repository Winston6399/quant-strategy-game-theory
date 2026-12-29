"""Rational-input implementation. Python standard library only."""
from fractions import Fraction as Q
from random import Random


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def inverse(matrix):
    n = len(matrix)
    rows = [list(row) + [Q(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    # Positive definiteness ensures every leading Schur pivot is positive.
    for i in range(n):
        pivot = rows[i][i]
        assert pivot > 0
        rows[i] = [v / pivot for v in rows[i]]
        for j in range(n):
            if j != i:
                k = rows[j][i]
                rows[j] = [v-k*w for v, w in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


class RationalPortfolio:
    def __init__(self, d, horizon, seed=None):
        if d < 1 or horizon < 1:
            raise ValueError("dimension and horizon must be positive")
        self.d, self.horizon = d, horizon
        self.bits = (horizon-1).bit_length()
        margin = 2**20 * (d*(horizon+2))**5
        self.grid = 1 << (margin**10-1).bit_length()
        self.cap = 2**20*d * (4*d*(horizon+1)-1).bit_length()
        self.rng = Random(seed)
        self.steps = 0
        self.reset()

    def reset(self):
        self.x = [Q(1, self.d)] * self.d
        self.slope = [Q(0)] * (self.d-1)
        self.rows = []

    def weights(self):
        return tuple((self.horizon*z+Q(1,self.d))/(self.horizon+1) for z in self.x)

    def gradient(self, row):
        gain = dot(row, self.x)
        return [(row[-1]-v)/gain for v in row[:-1]]

    def geometry(self):
        x, n = self.x, self.d-1
        terms = [(16384, [(-Q(i == j)/x[j] if j < n else 1/x[-1])
                          for i in range(n)]) for j in range(self.d)]
        terms.extend((w, self.gradient(row)) for w, row in self.rows)
        H = [[sum(w*g[i]*g[j] for w, g in terms) for j in range(n)] for i in range(n)]
        return inverse(H), terms

    def rounded(self, v):
        return Q(round(v*self.grid), self.grid)

    def observe(self, row):
        if self.steps >= self.horizon:
            raise ValueError("announced horizon exhausted")
        data = tuple(map(Q, row))
        if len(data) != self.d or min(data) < 0 or max(data) == 0:
            raise ValueError("invalid return vector")
        self.steps += 1
        if self.d == 1 or self.d > self.horizon:
            return False
        add = sum(data)/(self.d*self.horizon)
        data = tuple(z+add for z in data)
        g = self.gradient(data)
        inv, terms = self.geometry()
        s = dot(g, [dot(row, g) for row in inv])
        ticks = 1 << self.bits
        threshold = max(1, -((-s.numerator*ticks)//s.denominator))
        hit = self.rng.getrandbits(self.bits) < threshold
        w = Q(ticks, threshold) if hit else Q(0)
        self.slope = [self.rounded(v+(1-w)*z) for v, z in zip(self.slope, g)]
        if hit:
            self.rows.append((w, data))
            if len(self.rows) == self.cap:
                self.reset()
                return True
            inv, terms = self.geometry()
        grad = self.slope.copy()
        for c, z in terms:
            leverage = dot(z, [dot(line, z) for line in inv])
            for i, zi in enumerate(z):
                grad[i] += c*(1+16*leverage)*zi
        first = [self.rounded(v-dot(line, grad)) for v, line in zip(self.x, inv)]
        self.x = first + [1-sum(first)]
        assert min(self.x) > 0
        return hit


class AnytimePortfolio:
    """Successive fresh rational portfolios with doubly exponential horizons."""
    def __init__(self, dimension, seed=None):
        self.engine = RationalPortfolio(dimension, 2, seed)

    def weights(self):
        return self.engine.weights()

    def observe(self, row):
        current = self.engine
        hit = current.observe(row)
        if current.steps == current.horizon:
            self.engine = RationalPortfolio(current.d, current.horizon**2, 0)
            self.engine.rng = current.rng
        return hit


if __name__ == "__main__":
    from copy import deepcopy
    from math import log
    from fast import Portfolio
    data = [(1,0,0),(0,1,0),(0,0,1),(Q(1,7),1,Q(2,5))]
    largest = 0.
    hits = 0
    for seed in range(8):
        exact = RationalPortfolio(3, 20, seed)
        numeric = Portfolio(3, 20, seed)
        for t in range(20):
            r = data[t % len(data)]
            assert sum(exact.weights()) == 1 and min(exact.weights()) > 0
            largest = max(largest, *(abs(float(v)-w) for v,w in zip(exact.weights(), numeric.weights())))
            hit = exact.observe(r)
            hits += hit
            assert hit == numeric.observe(list(map(float,r)))[0]
    assert largest < 1e-10 and hits > 0
    anytime = AnytimePortfolio(3, 13)
    observed = []
    for t in range(23):
        observed.append(anytime.engine.horizon)
        assert sum(anytime.weights()) == 1
        anytime.observe(data[t % len(data)])
    assert observed == [2]*2 + [4]*4 + [16]*16 + [256]
    print(f"160 rational trades, {hits} hits, maximum binary64 coordinate discrepancy {largest:.3g}")
    class AllMiss:
        def getrandbits(self, n):
            return (1 << n) - 1

    counter = RationalPortfolio(2, 128)
    counter.rng = AllMiss()
    tau = Q(1, 1000*16384)
    regret = 0.
    for _ in range(counter.horizon):
        if abs(counter.x[0]-Q(1,2)) <= tau:
            candidates = []
            for winner in (0,1):
                branch = deepcopy(counter)
                branch.observe([int(i == winner) for i in (0,1)])
                candidates.append(abs(branch.x[0]-Q(1,2)))
            winner = candidates.index(max(candidates))
        else:
            winner = int(counter.x[0] > Q(1,2))
        regret += log(float(Q(1,2)/counter.weights()[winner]))
        assert not counter.observe([int(i == winner) for i in (0,1)])
    assert regret >= (counter.horizon-3)*float(tau)
    print(f"128-date all-miss witness, regret to uniform {regret:.9g}")

"""Dyadic confidence amplification, binary64 reference. See DYADIC-BOOST.md.

The theorem-sized replication count can be very large. The command-line smoke
test deliberately uses small counts to check the wealth algebra and schedule.
"""
from math import ceil, exp, log, log1p
from random import Random, SystemRandom

from check import LAM, MU, dot
from fast import Portfolio


def logsum(values):
    top = max(values)
    return top + log(sum(exp(z-top) for z in values))


def mix(logs, ports):
    total = logsum(logs)
    weights = [exp(z-total) for z in logs]
    return tuple(sum(w*p[i] for w, p in zip(weights, ports)) for i in range(len(ports[0])))


def copy_budget(d, padded, delta):
    h = padded.bit_length()
    inv_floor = d*(padded+1)
    H = (2 + LAM*d*log(inv_floor)
         + MU/2*(d-1)*log((2*padded**2+LAM)*inv_floor**2))
    G = 2*h*(8*H+log(4*padded))
    inv_x = 1+(G+log(inv_floor))/H
    log_net = (d-1)*log1p(2*padded*inv_floor)
    return ceil(8*inv_x*(log_net+log(2*padded)-log(delta)))


class Interval:
    def __init__(self, d, level, start, count, padded, rng):
        self.start = start
        self.length = 1 << level
        self.copies = [Portfolio(d, padded, 0) for _ in range(count)]
        for copy in self.copies:
            copy.rng = rng
        self.mass = [0.] * level
        self.live = [log(self.length/(self.length+1))-log(count)] * count
        self.banked = -log(self.length+1)

    def weights(self, descendants, t):
        for level in range(len(descendants)):
            if t % (1 << level) == 0:
                self.mass[level] = 0.  # relative to one common prior mass
        self.bank = mix(self.mass, descendants)
        self.portfolios = [c.weights() for c in self.copies]
        return mix([self.banked]+self.live, [self.bank]+self.portfolios)

    def observe(self, row, descendants, t):
        bank_gain = log(dot(self.bank, row))
        for level, p in enumerate(descendants):
            self.mass[level] += log(dot(p, row))-bank_gain
        grew = [z+log(dot(p, row)) for z, p in zip(self.live, self.portfolios)]
        self.banked += bank_gain
        remaining = self.length-(t-self.start)
        if remaining > 1:
            hazard = 1/remaining
            self.banked = logsum([self.banked, logsum(grew)+log(hazard)])
            grew = [z+log1p(-hazard) for z in grew]
        scale = logsum([self.banked]+grew)
        self.banked -= scale
        self.live = [z-scale for z in grew]
        for c in self.copies:
            c.observe(row)


class InsuredPortfolio:
    def __init__(self, d, horizon, delta, seed=None, *, diagnostic_copies=None):
        if min(d, horizon) < 1 or not 0 < delta < 1:
            raise ValueError("positive dimension and horizon, and 0 < delta < 1 required")
        self.d, self.horizon = d, horizon
        self.padded = 1 << (horizon-1).bit_length()
        self.uniform = (1/d,)*d
        self.levels = 0 if d == 1 or d > horizon else self.padded.bit_length()-1
        self.count = (copy_budget(d,self.padded,delta) if diagnostic_copies is None
                      else diagnostic_copies)
        if self.count <= 0:
            raise ValueError("replication count must be positive")
        self.rng = SystemRandom() if seed is None else Random(seed)
        self.nodes = {}
        self.t = 0
        self.plays = None

    def weights(self):
        if self.t >= self.horizon:
            raise ValueError("announced horizon exhausted")
        if self.plays is None:
            self.plays = [self.uniform]
            for level in range(1, self.levels+1):
                if self.t % (1 << level) == 0:
                    self.nodes[level] = Interval(self.d, level, self.t, self.count,
                                                 self.padded, self.rng)
                self.plays.append(self.nodes[level].weights(self.plays, self.t))
        return self.plays[-1]

    def observe(self, row):
        if len(row) != self.d or min(row) < 0 or max(row) <= 0:
            raise ValueError("invalid return vector")
        self.weights()
        scale = max(row)
        row = tuple(v/scale for v in row)
        for level in range(1, self.levels+1):
            self.nodes[level].observe(row, self.plays[:level], self.t)
        self.plays = None
        self.t += 1


if __name__ == "__main__":
    n, k = 23, 3
    master = InsuredPortfolio(3, n, .05, 213, diagnostic_copies=k)
    earned = 1.
    # Explicit root switch accounts on the same internally generated plays.
    width = master.padded
    exact = [[1/(k*(width+1))]*(width+1) for _ in range(k)]
    largest = 0.
    for t in range(n):
        w = master.weights()
        assert min(w) > 0 and abs(sum(w)-1) < 1e-12
        # Adaptive row observes the published portfolio.
        winner = min(range(3), key=w.__getitem__)
        row = [1. if i == winner else .3 for i in range(3)]
        root = master.nodes[master.levels]
        for i, p in enumerate(root.portfolios):
            for switch in range(width+1):
                exact[i][switch] *= dot(p if t < switch else root.bank, row)
        earned *= dot(w,row)
        direct = sum(map(sum,exact))
        largest = max(largest,abs(direct/earned-1))
        master.observe(row)
    assert largest < 1e-12
    print(f"{n} adaptive rounds, {k} diagnostic copies per node; maximum relative switch-account error {largest:.3g}")

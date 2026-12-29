"""Rounded rational dyadic confidence master. Confidence input m means 1-2**(-m)."""
from fractions import Fraction as Q
from random import Random, SystemRandom
from rational import RationalPortfolio, dot


def upward(value, grid):
    return Q(-((-value.numerator*grid)//value.denominator),grid)


def protect(vector, grid):
    scale = 1-Q(len(vector),grid)
    result = [upward(scale*v,grid) for v in vector]
    result[0] += 1-sum(result)
    return tuple(result)


def mix(shares, ports):
    total = sum(shares)
    return tuple(sum(w*p[i] for w,p in zip(shares,ports))/total for i in range(len(ports[0])))


def parameters(d, p, confidence_bits):
    h = p.bit_length()
    l = (4*d*(p+1)-1).bit_length()
    H = 2**20*d*l
    G = 2*h*(8*H+4*l)
    raw = 8*(4*d*l+2*l+confidence_bits)*(H+G+2*l)
    return (raw+H-1)//H


class Interval:
    def __init__(self, d, level, start, k, p, grid, rng):
        self.start, self.width, self.grid = start, 1 << level, grid
        self.copies = [RationalPortfolio(d,p,0) for _ in range(k)]
        for copy in self.copies:
            copy.rng = rng
        self.prior = Q(1,2*self.width-2)
        self.masses = [self.prior]*level
        self.shares = protect([Q(1,self.width+1)]+[Q(self.width,k*(self.width+1))]*k,grid)

    def weights(self, children, t):
        for level in range(len(children)):
            if t % (1 << level) == 0:
                self.masses[level] = self.prior
        self.raw_bank = mix(self.masses,children)
        self.ports = [protect(self.raw_bank,self.grid)]+[c.weights() for c in self.copies]
        return protect(mix(self.shares,self.ports),self.grid)

    def observe(self, r, children, t):
        denom = dot(r,self.raw_bank)
        self.masses = [upward(w*dot(r,p)/denom,self.grid) for w,p in zip(self.masses,children)]
        grew = [w*dot(r,p) for w,p in zip(self.shares,self.ports)]
        remaining = self.width-(t-self.start)
        if remaining > 1:
            grew[0] += sum(grew[1:])/remaining
            for i in range(1,len(grew)):
                grew[i] *= Q(remaining-1,remaining)
        total = sum(grew)
        self.shares = protect([v/total for v in grew],self.grid)
        for c in self.copies:
            c.observe(r)


class RationalInsured:
    def __init__(self, dimension, horizon, confidence_bits, seed=None, *, diagnostic_copies=None):
        if min(dimension,horizon,confidence_bits) < 1:
            raise ValueError("positive integer dimension, horizon and confidence bits required")
        self.d, self.horizon = dimension,horizon
        self.p = 1 << (horizon-1).bit_length()
        self.levels = self.p.bit_length()-1 if 1 < dimension <= horizon else 0
        self.k = (parameters(dimension,self.p,confidence_bits) if diagnostic_copies is None
                  else diagnostic_copies)
        if self.k < 1:
            raise ValueError("replication count must be positive")
        self.grid = 1 << (16*self.p**2*(self.k+dimension+self.p.bit_length()+1)-1).bit_length()
        self.nodes, self.plays, self.t = {}, None, 0
        self.rng = SystemRandom() if seed is None else Random(seed)

    def weights(self):
        if self.t >= self.horizon:
            raise ValueError("announced horizon exhausted")
        if self.plays is None:
            self.plays = [(Q(1,self.d),)*self.d]
            for level in range(1,self.levels+1):
                if self.t % (1 << level) == 0:
                    self.nodes[level] = Interval(self.d,level,self.t,self.k,self.p,self.grid,self.rng)
                self.plays.append(self.nodes[level].weights(self.plays,self.t))
        return self.plays[-1]

    def observe(self,row):
        r = tuple(map(Q,row))
        if len(r) != self.d or min(r) < 0 or max(r) == 0:
            raise ValueError("invalid return vector")
        self.weights()
        for level in range(1,self.levels+1):
            self.nodes[level].observe(r,self.plays[:level],self.t)
        self.plays = None
        self.t += 1


class AnytimeInsured:
    """One confidence event covers every finite date under the stated bit model."""
    def __init__(self, dimension, confidence_bits, seed=None, *, diagnostic_copies=None):
        self.stage = 0
        self.m = confidence_bits
        self.d = dimension
        self.diagnostic = diagnostic_copies
        self.engine = RationalInsured(dimension,2,confidence_bits+1,seed,
                                      diagnostic_copies=diagnostic_copies)

    def weights(self):
        return self.engine.weights()

    def observe(self,row):
        old = self.engine
        old.observe(row)
        if old.t == old.horizon:
            self.stage += 1
            self.engine = RationalInsured(self.d,old.horizon**2,self.m+self.stage+1,0,
                                          diagnostic_copies=self.diagnostic)
            self.engine.rng = old.rng


if __name__ == "__main__":
    k,n = 3,17
    master = RationalInsured(3,n,5,91,diagnostic_copies=k)
    width = master.p
    accounts = [[Q(1,k*(width+1))]*(width+1) for _ in range(k)]
    actual = Q(1)
    worst = Q(1)
    for t in range(n):
        w = master.weights()
        assert sum(w) == 1 and min(w) > 0
        winner = min(range(3),key=w.__getitem__)
        r = tuple(Q(i == winner) for i in range(3))
        root = master.nodes[master.levels]
        for i,p in enumerate(root.ports[1:]):
            for h in range(width+1):
                accounts[i][h] *= dot(p if t < h else root.ports[0],r)
        actual *= dot(w,r)
        ratio = actual/sum(map(sum,accounts))
        worst = min(worst,ratio)
        assert ratio >= (1-Q(3,master.grid))**(t+1)*(1-Q(k+1,master.grid))**(t+2)
        master.observe(r)
    print(f"{n} adaptive rational trades; minimum rounded/literal account wealth {float(worst):.9f}")
    streaming = AnytimeInsured(2,5,seed=46,diagnostic_copies=2)
    lengths = []
    for _ in range(23):
        p = streaming.weights()
        lengths.append(streaming.engine.horizon)
        streaming.observe([int(p[0] <= p[1]),int(p[0] > p[1])])
    assert lengths == [2]*2+[4]*4+[16]*16+[256]

"""Reference implementation of the unknown binary hierarchy algorithm.

The optional uniform mixture and epoch resets implement the exceptional-row
variant. Local Newton learners use binary64 arithmetic for simulation.
"""
from collections import Counter
from fractions import Fraction
from math import ceil, log2
from verify import crosses, prediction


class Binary:
    def __init__(self, horizon):
        levels = ceil(log2(2*horizon+2))
        self.intervals = []
        for j in range(1, levels):
            lo, hi = 2**(-j-1), 2**(-j)
            self.intervals.extend(((lo,hi),(1-hi,1-lo)))
        size = len(self.intervals)
        self.y = [0.5]*size
        self.metric = [1.0]*size
        self.shares = [1/size]*size

    def local_weight(self, i):
        lo,hi = self.intervals[i]
        return lo+(hi-lo)*self.y[i]

    def weight(self):
        return sum(s*self.local_weight(i) for i,s in enumerate(self.shares))

    def update(self, left, right):
        for i,(lo,hi) in enumerate(self.intervals):
            p = self.local_weight(i)
            gain = left*p+right*(1-p)
            gradient = (right-left)*(hi-lo)/gain
            self.metric[i] += gradient**2
            self.y[i] = min(1,max(0,self.y[i]-4*gradient/self.metric[i]))
            self.shares[i] *= gain
        total = sum(self.shares)
        self.shares = [s/total for s in self.shares]


class Hierarchy:
    def __init__(self, dimension, horizon):
        if dimension < 1 or horizon < 1:
            raise ValueError("dimension and horizon must be positive")
        self.d, self.horizon = dimension, horizon
        self.family, self.counts, self.active = set(), Counter(), {}
        self.failures = 0

    def play(self):
        overrides = {}
        for node,(a,b,learner) in self.active.items():
            p = learner.weight()
            overrides[node] = {a:p,b:1-p}
        w = prediction(self.d,self.counts,self.family,overrides,Fraction(1,self.d))
        mix = 1/(self.horizon+1)
        return [(1-mix)*float(v)+mix/self.d for v in w]

    def observe(self, row):
        if len(row) != self.d or min(row)<0 or max(row)<=0:
            raise ValueError("expected a nonzero nonnegative return vector")
        groups = {}
        for i,value in enumerate(row):
            if value:
                groups[value] = groups.get(value,0) | (1 << i)
        support = sum(groups.values())
        added = {support,*groups.values()}
        if len(groups)>2 or any(crosses(a,b) for a in added for b in self.family):
            self.failures += 1
            self.family.clear()
            self.counts.clear()
            self.active.clear()
            return
        for node,(a,b,learner) in self.active.items():
            if node != support and node & support == support:
                learner.update(float(a & support == support),float(b & support == support))
            elif node == support and len(groups)==2:
                value = {mask:level/max(groups) for level,mask in groups.items()}
                learner.update(value[a],value[b])
        if len(groups)==2 and support not in self.active:
            a,b = sorted(groups.values())
            self.active[support] = (a,b,Binary(self.horizon))
        self.family.update(added)
        self.counts[support] += 1

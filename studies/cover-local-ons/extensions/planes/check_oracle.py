"""Reproduce exact span checks and grouped VB value comparisons (stdlib only).

The numerical test uses degree 10 at Chebyshev extrema in binary64. It tests
the value oracle; it does not implement the theorem's ellipsoid optimizer.
"""
from bisect import bisect_left
from fractions import Fraction
from itertools import combinations
from math import cos, fsum, log, pi, sqrt
from random import Random


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def direction(row):
    total = sum(row)
    return tuple(Fraction(x,total) for x in row)


def parameter(row, p, q):
    i = next(i for i in range(len(p)) if p[i] != q[i])
    s = (row[i]-p[i])/(q[i]-p[i])
    if all(x == a+s*(b-a) for x,a,b in zip(row,p,q)):
        return s
    return None


def extreme_rays(p, q):
    lower = max(-a/(b-a) for a,b in zip(p,q) if b>a)
    upper = min(-a/(b-a) for a,b in zip(p,q) if b<a)
    endpoints = [tuple(a+t*(b-a) for a,b in zip(p,q)) for t in (lower,upper)]
    return endpoints


def terms(alpha, z):
    beta = 1-alpha
    g = alpha*z + beta*(1-z)
    return [-log(g), (alpha/g)**2, (alpha/g)*(beta/g), (beta/g)**2]


class Table:
    def __init__(self, u, v, floor, degree=10):
        self.u, self.v = u, v
        edges = [floor/4]
        while edges[-1] < .5:
            edges.append(min(.5,edges[-1]*1.25))
        self.edges = edges+[1-x for x in reversed(edges[:-1])]
        self.nodes, self.values = [], []
        for lo,hi in zip(self.edges,self.edges[1:]):
            self.nodes.append([lo+(hi-lo)*(1-cos(j*pi/degree))/2
                               for j in range(degree+1)])
            self.values.append([[0.0]*4 for _ in range(degree+1)])
        self.barycentric = [(-1)**i*(.5 if i in (0,degree) else 1)
                            for i in range(degree+1)]
        self.size = 0

    def insert(self, alpha):
        for nodes, cell in zip(self.nodes,self.values):
            for z, target in zip(nodes,cell):
                for j,value in enumerate(terms(alpha,z)):
                    target[j] += value
        self.size += 1

    def query(self, z):
        assert self.edges[0] <= z <= self.edges[-1]
        cell = max(0,bisect_left(self.edges,z)-1)
        nodes, values = self.nodes[cell], self.values[cell]
        if z in nodes:
            return values[nodes.index(z)]
        coeff = [w/(z-x) for w,x in zip(self.barycentric,nodes)]
        total = fsum(coeff)
        return [fsum(a*b[j] for a,b in zip(coeff,values))/total for j in range(4)]


class Planes:
    def __init__(self, floor):
        self.anchors, self.tables = [], {}
        self.floor = floor

    def insert(self, row):
        row = direction(row)
        if row in self.anchors:
            key = (self.anchors.index(row),)*2
            p = q = row
        else:
            for i,j in combinations(range(len(self.anchors)),2):
                x,y = self.anchors[i], self.anchors[j]
                if parameter(row,x,y) is not None:
                    key = (i,j)
                    p,q = extreme_rays(x,y)
                    break
            else:
                key = (len(self.anchors),)*2
                self.anchors.append(row)
                p = q = row
        t = parameter(row,p,q) if p!=q else Fraction(0)
        left, right = (1-t)*max(p), t*max(q)
        scale = left+right
        alpha = left/scale
        u = tuple(x/max(p) for x in p)
        v = tuple(x/max(q) for x in q)
        represented = tuple(alpha*x+(1-alpha)*y for x,y in zip(u,v))
        assert direction(represented) == row and 0 <= alpha <= 1
        if key not in self.tables:
            self.tables[key] = Table(tuple(map(float,u)),tuple(map(float,v)),self.floor)
        self.tables[key].insert(float(alpha))
        return tuple(map(float,represented))


def logdet(matrix):
    d = len(matrix)
    lower = [[0.0]*d for _ in range(d)]
    for i in range(d):
        for j in range(i+1):
            a = matrix[i][j]-dot(lower[i][:j],lower[j][:j])
            lower[i][j] = sqrt(a) if i==j else a/lower[j][j]
    return 2*sum(log(lower[i][i]) for i in range(d))


def value(w,data,grouped,barrier=16,volume=7):
    # Use columns e_i-e_last. Changing tangent basis shifts both values equally.
    d = len(w)
    h = [[barrier*(int(i==j)/w[i]**2+1/w[-1]**2) for j in range(d-1)]
         for i in range(d-1)]
    loss = -barrier*sum(map(log,w))
    if grouped:
        for tab in data.tables.values():
            u,v = tab.u,tab.v
            a,b = dot(w,u),dot(w,v)
            c = a+b
            f,uu,uv,vv = tab.query(a/c)
            loss += f-tab.size*log(c)
            for i in range(d-1):
                e,g = u[i]-u[-1],v[i]-v[-1]
                for j in range(d-1):
                    ej,gj = u[j]-u[-1],v[j]-v[-1]
                    h[i][j] += (uu*e*ej+uv*(e*gj+ej*g)+vv*g*gj)/c**2
    else:
        for r in data:
            gain = dot(w,r)
            loss -= log(gain)
            for i in range(d-1):
                for j in range(d-1):
                    h[i][j] += (r[i]-r[-1])*(r[j]-r[-1])/gain**2
    return loss+volume/2*logdet(h)


def run():
    rng = Random(41206)
    d,total = 6,96
    floor = 8/(total+16*d+7*(d-1))
    # Unrelated planes, intersection, singleton, extreme payoff ratios.
    rays = [(7,2,1,5,1,4),(1,6,3,1,3,1),(2,1,7,4,1,2),
            (1,0,0,0,0,0),(0,1,0,0,0,0)]
    pairs = [(0,1),(0,2),(3,4)]
    book,rows = Planes(floor),[]
    worst = 0
    for t in range(total):
        i,j = pairs[t%3]
        a = 0 if t%13==0 else rng.randrange(1,10**6)
        b = 1 if t%11==0 else rng.randrange(1,10**6)
        rows.append(book.insert([a*x+b*y for x,y in zip(rays[i],rays[j])]))
        assert len(book.anchors) <= 2*len(pairs)
        for v in ([rng.random() for _ in range(d)],[1]+[0]*(d-1)):
            w = [floor+(1-d*floor)*x/sum(v) for x in v]
            error = abs(value(w,book,True)-value(w,rows,False))
            worst = max(worst,error)
            assert error < 1e-8, (t,error)
    print(f"{total} updates, {2*total} queries, {len(book.anchors)} anchors, "
          f"{len(book.tables)} used groups; max absolute VB discrepancy {worst:.3g}")


if __name__ == "__main__":
    run()

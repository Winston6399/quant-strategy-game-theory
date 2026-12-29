"""Independent checks for graded-deletions.md (Python 3, standard library).

The numerical oracle uses Lobatto samples and positive Gauss-Legendre
quadrature. Its binary64 tolerances are for reproduction, not a certificate
for the arithmetic-model integration lemma.
"""
from fractions import Fraction as F
from math import cos, exp, factorial, log, pi, prod


def gauss_rule(n):
    rule = []
    for j in range(n):
        z = cos(pi*(j+0.75)/(n+0.5))
        for _ in range(15):
            a, b = 1., z
            for k in range(2, n+1):
                a, b = b, ((2*k-1)*z*b-(k-1)*a)/k
            deriv = n*(a-z*b)/(1-z*z)
            step = b/deriv
            z -= step
            if abs(step) < 1e-15:
                break
        rule.append(((1+z)/2, 1/((1-z*z)*deriv*deriv)))
    return rule


class Table:
    """One soft descriptor. No price history is retained."""
    def __init__(self, bins=28, degree=12):
        self.nodes = [(1-cos(pi*j/degree))/2 for j in range(degree+1)]
        self.bary = [(-1)**j*(0.5 if j in (0,degree) else 1.)
                     for j in range(degree+1)]
        self.pieces = []
        for j in range(2, bins+1):
            a = 2.**(-j)
            for u, v in ((a,1.5*a),(1.5*a,2*a)):
                for l,r in ((u,v),(1-v,1-u)):
                    xs = [l+(r-l)*s for s in self.nodes]
                    self.pieces.append((l,r,xs,[0.]*len(xs)))
        self.n = 0

    def insert(self, a, b):
        assert max(a,b) == 1
        for _,_,xs,values in self.pieces:
            for i,x in enumerate(xs):
                values[i] += log(a*x+b*(1-x))
        self.n += 1

    def remove_one(self):
        assert self.n >= 1
        shrink = (self.n-1)/self.n
        for _,_,_,values in self.pieces:
            for i in range(len(values)):
                values[i] *= shrink
        self.n -= 1

    def interpolate(self, vals, y):
        for k,s in enumerate(self.nodes):
            if abs(y-s) < 1e-14:
                return vals[k]
        weights = [b/(y-s) for b,s in zip(self.bary,self.nodes)]
        return sum(w*v for w,v in zip(weights,vals))/sum(weights)

    def integrate(self, left_count=0, right_count=0):
        rules = gauss_rule(24)
        records = []
        for l,r,xs,values in self.pieces:
            vals = [v+left_count*log(x)+right_count*log(1-x)
                    for v,x in zip(values,xs)]
            lo,hi = 0.,1.
            for _ in range(45):
                s,t = (2*lo+hi)/3,(lo+2*hi)/3
                if self.interpolate(vals,s)>self.interpolate(vals,t):
                    hi=t
                else:
                    lo=s
            center = (lo+hi)/2
            peak = self.interpolate(vals,center)
            records.append((l,r,vals,center,peak))
        maxlog = max(z[-1] for z in records)
        z,px = 0.,0.
        for l,r,vals,center,peak in records:
            if peak < maxlog-34:
                continue
            ends = []
            for edge in (0.,1.):
                inside,outside = center,edge
                if self.interpolate(vals,edge) >= maxlog-36:
                    inside=edge
                else:
                    for _ in range(43):
                        m = (inside+outside)/2
                        if self.interpolate(vals,m) >= maxlog-36:
                            inside=m
                        else:
                            outside=m
                ends.append(inside)
            width = ends[1]-ends[0]
            for t,w in rules:
                y = ends[0]+width*t
                weight=(r-l)*width*w*exp(self.interpolate(vals,y)-maxlog)
                z += weight
                px += (l+(r-l)*y)*weight
        return px/z,maxlog+log(z)


def beta_ratio(a,b):
    return F(factorial(a)*factorial(b),factorial(a+b+1))


def exact_mean(rows,left,right):
    coef = [F(1)]
    for a,b in rows:
        nxt = [F(0)]*(len(coef)+1)
        for j,v in enumerate(coef):
            nxt[j] += b*v
            nxt[j+1] += a*v
        coef = nxt
    n = len(rows)
    z = sum(c*beta_ratio(left+j,right+n-j) for j,c in enumerate(coef))
    px = sum(c*beta_ratio(left+j+1,right+n-j) for j,c in enumerate(coef))
    return px/z


def main():
    rows = [(F(1),F(1,17)),(F(1,200),F(1)),(F(1),F(2,5))]*5
    table = Table()
    for a,b in rows:
        table.insert(float(a),float(b))
    for h,l in ((0,0),(6,8),(1000,201)):
        approx,_ = table.integrate(h,l)
        exact = float(exact_mean(rows,h,l))
        assert abs(approx-exact) < 2e-7, (approx,exact)
    # Equal counts of symmetric pairs retain conditional mean 1/2 even
    # after repeated proportional removals produce noninteger powers.
    symmetric = Table()
    for i in range(3,9):
        symmetric.insert(1,1/i)
        symmetric.insert(1/i,1)
    for _ in range(4):
        symmetric.remove_one()
        x,_ = symmetric.integrate(3,3)
        assert abs(x-0.5) < 1e-10
    # Independent direct quadrature of the non-symmetric fractional case.
    table.remove_one()
    m,zlog = table.integrate(2,4)
    z,px = 0.,0.
    for x,w in gauss_rule(96):
        dens = x*x*(1-x)**4*prod(
            (float(a)*x+float(b)*(1-x))**(14/15) for a,b in rows)
        z += w*dens
        px += w*dens*x
    assert abs(m-px/z)<1e-9 and abs(zlog-log(z))<1e-9
    print("integer, concentrated, symmetric and fractional oracle checks passed")


if __name__ == "__main__":
    main()

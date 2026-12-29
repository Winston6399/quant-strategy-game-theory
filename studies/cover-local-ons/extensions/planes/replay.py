"""Three-asset decision replay against full-history VB, in binary64.

Finite-difference Newton is only the simulation solver. The independent
gradient certificate uses raw rows and the analytic volumetric derivative.
"""
from itertools import permutations
from math import log
from random import Random
from check_oracle import Planes, dot, value


def move(w, dx, dy):
    return [w[0]+dx,w[1]+dy,w[2]-dx-dy]


def optimize(w, oracle, floor):
    for _ in range(15):
        base = oracle(w)
        h = min(0.00005,min(w)/50)
        xp,xm,yp,ym = [oracle(move(w,dx,dy)) for dx,dy in
                       ((h,0),(-h,0),(0,h),(0,-h))]
        gx,gy = (xp-xm)/(2*h),(yp-ym)/(2*h)
        if max(abs(gx),abs(gy)) < 2e-6:
            break
        a,b = (xp+xm-2*base)/h**2,(yp+ym-2*base)/h**2
        c = (oracle(move(w,h,h))-oracle(move(w,h,-h))
             -oracle(move(w,-h,h))+oracle(move(w,-h,-h)))/(4*h*h)
        det = a*b-c*c
        assert min(a,b,det)>0
        dx,dy = (-b*gx+c*gy)/det,(c*gx-a*gy)/det
        rate = 1.
        for _ in range(35):
            trial = move(w,dx*rate,dy*rate)
            if min(trial)>floor and oracle(trial)<=base+1e-13:
                w = trial
                break
            rate /= 2
        else:
            break
    return w


def gap(w, rows, floor):
    factors = [(1,r) for r in rows]
    factors.extend((16,tuple(int(i==j) for i in range(3))) for j in range(3))
    h = [(weight,(r[0]-r[2])/dot(w,r),(r[1]-r[2])/dot(w,r))
         for weight,r in factors]
    a = sum(weight*x*x for weight,x,y in h)
    b = sum(weight*y*y for weight,x,y in h)
    c = sum(weight*x*y for weight,x,y in h)
    det = a*b-c*c
    grad = [0.,0.,0.]
    for weight,x,y in h:
        leverage = (b*x*x-2*c*x*y+a*y*y)/det
        grad[0] -= weight*(1+7*leverage)*x
        grad[1] -= weight*(1+7*leverage)*y
    # Convex tangent gap over the entire floored simplex.
    return dot(w,grad) - floor*sum(grad) - (1-3*floor)*min(grad)


def run():
    T,d = 64,3
    floor = 8/(T+16*d+7*(d-1))
    book,rows = Planes(floor),[]
    w = [1/3]*3
    exact = w.copy()
    rng = Random(48)
    difference = wealth_diff = certificate = 0.
    for t in range(T):
        w = optimize(w,lambda x:value(x,book,True),floor)
        exact = optimize(exact,lambda x:value(x,rows,False),floor)
        certificate = max(certificate,gap(w,rows,floor),gap(exact,rows,floor))
        difference = max(difference,max(abs(x-y) for x,y in zip(w,exact)))
        # Repeated crossing supports with time-varying, sometimes rare winners.
        i,j,_ = list(permutations(range(3)))[t%6]
        row = [0]*3
        row[i],row[j] = rng.randrange(1,100), 1 if t%5 else 3000
        wealth_diff += log(dot(w,row)/dot(exact,row))
        rows.append(book.insert(row))
    assert certificate < 2e-4 and difference < 5e-6 and abs(wealth_diff)<3e-5
    print(f"{T} online decisions; max coordinate difference {difference:.3g}; "
          f"cumulative log-wealth difference {wealth_diff:.3g}; "
          f"maximum true convex tangent gap {certificate:.3g}")


if __name__=='__main__':
    run()

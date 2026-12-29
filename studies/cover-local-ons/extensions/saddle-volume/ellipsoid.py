"""Central-cut reference used for short verification runs. Requires NumPy."""
import numpy as np
from check import State, basis


def ellipsoid(state, horizon, cap=200000):
    d, n = state.b.shape
    a = 1/(d*(horizon+1))
    tolerance = 1/(256*horizon)
    bmax = np.linalg.norm(state.b,axis=1).max()
    mmax = np.linalg.norm(state.m,axis=(1,2)).max()
    radius = 2+2*(bmax+32*np.sqrt(n*mmax/state.lam))
    dim = 2*n
    center = np.zeros(dim)
    shape = np.eye(dim)*(2+radius)**2
    for cuts in range(cap+1):
        x, v = center[:n], center[n:]
        w = state.weights(x)
        if np.min(w) < a:
            normal = np.r_[-state.chart[np.argmin(w)], np.zeros(n)]
        elif np.linalg.norm(v) > radius:
            normal = np.r_[np.zeros(n),v]
        else:
            _, grad, dual = state.evaluate(x,v)
            gap = grad @ x - (1-d*a)*min(state.chart @ grad)
            if max(gap,np.linalg.norm(dual)) <= tolerance:
                return x, v, cuts, max(gap,np.linalg.norm(dual))
            normal = np.r_[grad,-dual]
        vec = shape @ normal
        squared = normal @ vec
        if squared <= 0:
            raise ArithmeticError("floating-point ellipsoid lost positive definiteness")
        unit = vec/np.sqrt(squared)
        center -= unit/(dim+1)
        shape = (dim**2/(dim**2-1))*(shape-2/(dim+1)*np.outer(unit,unit))
        shape = (shape+shape.T)/2
    raise ArithmeticError("reference iteration limit reached")


if __name__ == "__main__":
    for d in (2,3):
        horizon = 5
        state = State.initial(d)
        for t in range(horizon):
            x,v,cuts,gap = ellipsoid(state,horizon)
            w = state.weights(x)
            row = np.eye(d)[t%d]
            enlarged = state.append(x,row)
            anchor = np.r_[v,0]
            state = enlarged.restrict(anchor,basis(enlarged.data(x,anchor)[3]))
            print(f"d={d} t={t+1} cuts={cuts} saddle residual={gap:.3g}")


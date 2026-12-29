"""Independent exact checks for the directed rounding and input interfaces."""
from fractions import Fraction as F
from random import Random
import numpy as np
from rational import State, rounded_vertices, eye, zeros, inverse, determinant, portfolios, grid_at_most, rational_basis, exact_tangent_basis


def check_vertex_minima():
    rng = Random(846297)
    count = 0
    drift_cases = 0
    for n in range(1, 7):
        d = n+1
        step = F(1, 2**20)
        def draw(shape):
            return np.array([F(rng.randint(-59, 59), rng.randint(2, 47))
                             for _ in range(int(np.prod(shape)))], dtype=object).reshape(shape)
        for _ in range(8):
            c, b, raw = draw((d,)), draw((d,n)), draw((d,n,n))
            ms = np.array([eye(n)+m.T @ m for m in raw],dtype=object)
            rounded = rounded_vertices(c,b,ms,step)
            for i in range(d):
                h = rounded.metrics[i]-ms[i]
                gradient = b[i]-rounded.b[i]
                penalty = c[i]-rounded.c[i]
                # Verify positive definiteness by exact symmetric elimination.
                pivoted = h.copy()
                for j in range(n):
                    assert pivoted[j,j] > 0
                    col = pivoted[j+1:,j]
                    pivoted[j+1:,j+1:] -= np.outer(col,col)/pivoted[j,j]
                assert penalty - (gradient @ inverse(h) @ gradient)/2 >= 0
                count += 1
                # Translate far from the rounding origin, then check the slope discriminant.
                u = draw((n,))*2**18
                k = draw((n,))
                val = penalty + gradient @ u + (u @ h @ u)/2
                slope = k @ (gradient + h @ u)
                assert slope**2 <= 2*val*(k @ h @ k)
                drift_cases += 1
    print(f"{count} vertex quadratics: nonnegative global minima and {drift_cases} translated slope checks")


def check_input_interfaces(exact_tangent=False):
    d = 2
    explicit = portfolios(d,exact_tangent=exact_tangent)
    prefixes = portfolios(d,normalized_prefixes=True,exact_tangent=exact_tangent)
    w, u = next(explicit), next(prefixes)
    rows = [[F(1),F(0)], [F(0),F(5)], [F(6,13),F(8,19)], [F(1),F(1)]]
    for t,row in enumerate(rows):
        assert np.array_equal(w,u) and sum(w)==1 and min(w)>0
        horizon = 2 if t<2 else 4
        step = grid_at_most(F(1,d*horizon*(horizon+1)))
        codes = [(x/max(row))//step for x in row]
        w, u = explicit.send(row), prefixes.send(codes)
    assert np.array_equal(w,u)
    if exact_tangent:
        print("Exact-tangent prefix and explicit trades agree across a restart")
        return
    # Repeated singular values, an exactly zero mixed derivative, and a tiny rational pivot.
    for j in [0, 1, 512]:
        tiny = F(0) if not j else F(1,2**j)
        mixed = np.array([[F(1),tiny],[F(1),-tiny],[F(1),tiny]],dtype=object)
        if not j:
            mixed[:] = F(0)
        q, normal = rational_basis(eye(3), mixed, F(1,1024))
        assert np.array_equal(q.T @ q,eye(2))
        assert np.array_equal(q.T @ normal,np.full(2,F(0)))
        # Here K >= I. This stronger Euclidean check also implies the normalized test.
        v = mixed.T @ normal
        assert v @ v <= F(1,1024000)**2
    print("Explicit and prefix trades agree across a restart; three rational normal checks passed")


def check_exact_tangents():
    count = 0
    distorted = 0
    for n in range(1,7):
        m = n+1
        col = np.array([F(1+i,2+i) for i in range(m)],dtype=object)
        metric = eye(m)+np.outer(col,col)
        for seed in range(6):
            lift = np.array([[F(((i+1)*(j+3)+seed)%7-3, 5+j)
                              for j in range(n)] for i in range(m)],dtype=object)
            if seed==0:
                lift[:] = F(0)
            elif seed==1:
                lift[:,-1] *= F(1,2**512)
            mixed = metric @ lift
            q, normal = exact_tangent_basis(metric,mixed,257)
            assert not any(lift.T @ normal)
            restricted = inverse(q.T @ metric @ q) @ (q.T @ mixed)
            assert np.array_equal(q @ restricted,lift)
            assert np.array_equal((q.T @ mixed).T @ restricted,mixed.T @ lift)
            distorted += int(not np.array_equal(q.T @ q,eye(n)))
            count += 1
    assert distorted
    print(f"{count} exact inverse-metric projections, {distorted} non-isometric bases")


def check_saddle_gradient():
    """Differentiate the signed bordered determinant using column multilinearity."""
    rng = Random(518732)
    def draw(shape):
        return np.array([F(rng.randint(-5, 5), rng.randint(1, 7))
                         for _ in range(int(np.prod(shape)))], dtype=object).reshape(shape)

    count = 0
    for d in range(2, 6):
        n = d-1
        chart = np.vstack((eye(n), -np.full(n, F(1), dtype=object)))
        for regular in (False, True):
            b, c, v = draw((d,n)), draw((d,)), draw((n,))
            ms = np.array([eye(n)+t.T @ t for t in draw((d,n,n))])
            if not regular:
                b[:] = ms @ v  # J vanishes exactly here.
            state = State(c,b,ms)
            w = np.array([F(i+1) for i in range(d)])
            w /= sum(w)
            m = sum(wi*mi for wi,mi in zip(w,ms))
            j = (b-ms @ v).T @ chart
            border = np.block([[np.diag(w*w), zeros((d,n)), 13*chart],
                               [zeros((n,d)), m, j],
                               [-13*chart.T, -j.T, zeros((n,n))]])
            assert determinant(border) == np.prod(w*w)*determinant(m)*determinant(state.local(w,v)[-1])
            gx, gv = state.gradient(w,v)
            directions = ([(r,zeros(n)) for r in eye(n)] + [(zeros(n),r) for r in eye(n)]
                          + [(draw((n,)),draw((n,)))])
            for (h,k), slope in zip(directions, state.bordered_slopes(w,v,directions)):
                assert slope == gx @ h + gv @ k
                count += 1
    print(f"{count} exact coordinate and joint gradient checks by bordered determinants")


def check_bordered_trades():
    fast = portfolios(2, exact_tangent=True)
    border = portfolios(2, exact_tangent=True, bordered_oracle=True)
    w, u = next(fast), next(border)
    for row in [[F(1), F(0)], [F(0), F(1)], [F(1), F(1)], [F(2,3), F(1)]]:
        assert np.array_equal(w,u)
        w, u = fast.send(row), border.send(row)
    assert np.array_equal(w,u)
    print("Coordinate-determinant and trace oracles produced identical exact trades across a restart")


if __name__ == "__main__":
    check_vertex_minima()
    check_input_interfaces()
    check_input_interfaces(exact_tangent=True)
    check_exact_tangents()
    check_saddle_gradient()
    check_bordered_trades()

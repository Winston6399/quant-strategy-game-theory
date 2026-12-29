"""Exact rational reference for the finite-precision theorem. Requires NumPy.

NumPy arrays hold fractions.Fraction objects. No floating-point operations
select a portfolio, cut an ellipsoid, choose a basis, or update the state.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt
import numpy as np


def eye(n):
    return np.array([[F(i == j) for j in range(n)] for i in range(n)], dtype=object)


def zeros(shape):
    return np.full(shape, F(0), dtype=object)


def grid_at_most(x):
    """Largest power of two at most a positive rational."""
    if x <= 0:
        raise ValueError("positive grid scale required")
    k = x.numerator.bit_length() - x.denominator.bit_length()
    power = F(2)**k
    return power if power <= x else power/2


def snap(x, step):
    return round(x/step)*step


def snapped(arr, step):
    return np.array([snap(v, step) for v in arr.flat], dtype=object).reshape(arr.shape)


def rounded_vertices(c, b, metrics, step):
    """Directed grid rounding of a vertex pencil after isometric restriction."""
    n = b.shape[1]
    return State(snapped(c,step)-(n+2)*step, snapped(b,step),
                 snapped(metrics,step)+(2*n+1)*step*eye(n))


def rref(a, columns):
    """Gauss-Jordan on the first columns, carrying any right-hand sides."""
    a = a.copy()
    pivots = []
    for j in range(columns):
        i = len(pivots)
        h = next((r for r in range(i, len(a)) if a[r, j]), None)
        if h is None:
            continue
        a[[i, h]] = a[[h, i]]
        a[i] = a[i]/a[i, j]
        for r in range(len(a)):
            if r != i and a[r, j]:
                a[r] -= a[r, j]*a[i]
        pivots.append(j)
    return a, pivots


def inverse(a):
    n = len(a)
    reduced, pivots = rref(np.hstack((a, eye(n))), n)
    if len(pivots) != n:
        raise ArithmeticError("singular matrix")
    return reduced[:, n:]


def determinant(matrix):
    """Exact elimination on a rational square matrix, including singular inputs."""
    a = matrix.copy()
    result = F(1)
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j, i]), None)
        if j is None:
            return F(0)
        if i != j:
            a[[i, j]] = a[[j, i]]
            result = -result
        result *= a[i, i]
        for j in range(i+1, len(a)):
            if a[j, i]:
                a[j, i+1:] -= (a[j, i]/a[i, i])*a[i, i+1:]
    return result


def column_log_slope(matrix, base_det, velocity):
    total = F(0)
    for j in range(len(matrix)):
        if any(velocity[:, j]):
            replaced = matrix.copy()
            replaced[:, j] = velocity[:, j]
            total += determinant(replaced)
    return total/base_det


def exact_normal(metric, mixed):
    m = len(metric)
    system, pivots = rref((inverse(metric) @ mixed).T, m)
    free = next(j for j in range(m) if j not in pivots)
    normal = zeros(m)
    normal[free] = F(1)
    for i, j in enumerate(pivots):
        normal[j] = -system[i, free]
    normal /= max(abs(v) for v in normal)
    if normal[-1] < 0:
        normal = -normal
    return normal


def rational_basis(metric, mixed, eps):
    m, n = mixed.shape
    normal = exact_normal(metric, mixed)
    norm2 = normal @ normal
    upper = m*max(abs(v) for v in metric.flat)
    step = grid_at_most(eps/(64000*m*(1+upper)))
    # Each coordinate approximates the signed square root of an exact rational.
    def component(x):
        val = x*x/(norm2*step**2)
        return (step if x >= 0 else -step)*isqrt(val.numerator//val.denominator)
    axis = np.array([component(x) for x in normal], dtype=object)
    axis[-1] += 1
    reflector = eye(m) - 2*np.outer(axis, axis)/(axis @ axis)
    return reflector[:, :n], reflector[:, -1]


def exact_tangent_basis(metric, mixed, horizon):
    """Span the exact rational tangent hyperplane with controlled distortion."""
    m, n = mixed.shape
    normal = exact_normal(metric, mixed)
    pivot = max(range(m), key=lambda i: abs(normal[i]))
    indices = [i for i in range(m) if i != pivot]
    ratios = normal[indices]/normal[pivot]
    graph = eye(m)[:, indices]
    graph[pivot, :] = -ratios
    u = ratios @ ratios
    delta = grid_at_most(F(1,16*horizon))
    radicand = (1+u)/delta**2
    root = isqrt(radicand.numerator//radicand.denominator)
    upper = (root + int(root*root < radicand))*delta
    c = 1/(upper*(upper+1))
    outer = np.outer(ratios,ratios)
    q = graph @ (eye(n)-c*outer)
    gram_factor = 1-2*c*(1+u)+c*c*u*(1+u)
    if (not np.array_equal(q.T @ q, eye(n)+gram_factor*outer)
            or not 0 <= gram_factor*u <= (1+2*delta)**2-1
            or any(q.T @ normal)):
        raise ArithmeticError("invalid rational tangent basis")
    return q, normal


def cut(center, shape, normal, k):
    m = len(center)
    gamma = F(1, 32*m*m)
    normal = normal/max(abs(v) for v in normal)
    vec = shape @ normal
    sq = normal @ vec
    if sq <= 0:
        raise ArithmeticError("lost positive definiteness")
    root_lower = F(1, 2**(k+1))
    center_grid = grid_at_most(gamma*root_lower/(4*m))
    for j in range(m):
        ratio = vec[j]**2/(sq*((m+1)*center_grid)**2)
        shift = isqrt(ratio.numerator//ratio.denominator)*center_grid
        center[j] = snap(center[j] - (shift if vec[j] >= 0 else -shift), center_grid)
    ideal = F(m*m, m*m-1)*(shape-F(2, m+1)*np.outer(vec, vec)/sq)
    grid = grid_at_most(gamma*root_lower**2/m)
    return center, snapped((1+gamma)**2*ideal, grid) + (m*grid)*eye(m)


@dataclass
class State:
    c: np.ndarray
    b: np.ndarray
    metrics: np.ndarray

    @classmethod
    def initial(cls, d):
        n = d-1
        return cls(zeros(d), np.vstack((eye(n), zeros(n))),
                   np.array([eye(n) for _ in range(d)], dtype=object))

    def local(self, w, v):
        d = len(w)
        chart = np.vstack((eye(d-1), -np.full(d-1, F(1), dtype=object)))
        metric = sum((w[i]*self.metrics[i] for i in range(d)), zeros(self.metrics.shape[1:]))
        mv = self.metrics @ v
        mixed = (self.b-mv).T @ chart
        lift = inverse(metric) @ mixed
        relative = chart/w[:, None]
        primal = 169*relative.T @ relative + mixed.T @ lift
        return chart, metric, mv, mixed, lift, relative, primal

    def gradient(self, w, v):
        chart, metric, mv, _, lift, rel, primal = self.local(w, v)
        ki = inverse(primal)
        dual_mix = lift @ ki
        traces = np.array([np.trace(m @ dual_mix @ lift.T) for m in self.metrics])
        volume_x = -169*rel.T @ np.sum((rel @ ki)*rel, axis=1)-chart.T @ traces/2
        volume_v = -sum(m @ dual_mix @ r for m, r in zip(self.metrics, chart))
        gx = chart.T @ (self.c+self.b @ v-(mv @ v)/2) - 169*rel.sum(axis=0)+32*volume_x
        gv = w @ self.b-metric @ v+32*volume_v
        return gx, gv

    def bordered_slopes(self, w, v, directions):
        """Evaluate exact joint derivatives by column replacement in polynomial matrices."""
        d, n = self.b.shape
        chart = np.vstack((eye(n), -np.full(n, F(1), dtype=object)))
        mv = self.metrics @ v
        values = self.c + self.b @ v - (mv @ v)/2
        m = sum(wi*mi for wi,mi in zip(w,self.metrics))
        j = (self.b-mv).T @ chart
        border = np.block([[np.diag(w*w), zeros((d,n)), 13*chart],
                           [zeros((n,d)), m, j],
                           [-13*chart.T, -j.T, zeros((n,n))]])
        border_det, metric_det = determinant(border), determinant(m)
        slopes = []
        for h,k in directions:
            dw = chart @ h
            dm = sum(t*mi for t,mi in zip(dw,self.metrics))
            dj = -(self.metrics @ k).T @ chart
            velocity = np.block([[np.diag(2*w*dw), zeros((d,n)), zeros((d,n))],
                                 [zeros((n,d)), dm, dj],
                                 [zeros((n,d)), -dj.T, zeros((n,n))]])
            df = dw @ values + (w @ (self.b-mv)) @ k
            slopes.append(df-201*sum(dw/w)+16*(column_log_slope(border,border_det,velocity)
                                               -column_log_slope(m,metric_det,dm)))
        return np.array(slopes, dtype=object)

    def solve(self, horizon, *, bordered_oracle=False):
        d, n = self.b.shape
        eps, floor = F(1, 256*horizon), F(1, d*(horizon+1))
        bmax = max(sum(abs(t) for t in row) for row in self.b)
        mmax = max(sum(abs(t) for t in m.flat) for m in self.metrics)
        radius = 4+2*(bmax+32*n*(1+mmax))
        shape = (2+n*radius)**2*eye(2*n)
        center = zeros(2*n)
        # At the origin of the ellipsoid the portfolio is uniform.
        for j in range(n):
            center[j] = F(1, d)
        k = 0
        while True:
            x, v = center[:n], center[n:]
            w = np.append(x, 1-sum(x))
            normal = zeros(2*n)
            if min(w) < floor:
                i = min(range(d), key=lambda j: w[j])
                if i == n:
                    normal[:n] = F(1)
                else:
                    normal[i] = F(-1)
            elif max(abs(t) for t in v) > radius:
                i = max(range(n), key=lambda j: abs(v[j]))
                normal[n+i] = F(1 if v[i] > 0 else -1)
            else:
                if bordered_oracle:
                    axes = eye(2*n)
                    g = self.bordered_slopes(w,v,((z[:n],z[n:]) for z in axes))
                    gx, gv = g[:n], g[n:]
                else:
                    gx, gv = self.gradient(w, v)
                gap = gx @ x-floor*sum(gx)-(1-d*floor)*min(F(0),min(gx))
                if gap <= eps and gv @ gv <= eps**2:
                    return w, v, k
                normal = np.concatenate((gx, -gv))
            center, shape = cut(center, shape, normal, k)
            k += 1

    def update(self, w, v, row, horizon, *, exact_tangent=False):
        """Explicit rational input. Only the current row needs normalization."""
        d = len(w)
        maximum = max(row)
        if len(row) != d or min(row) < 0 or maximum <= 0:
            raise ValueError("expected nonnegative nonzero price relatives")
        prefix = grid_at_most(F(1, d*horizon*(horizon+1)))
        codes = [(F(r)/maximum)//prefix for r in row]
        return self.update_prefix(w, v, codes, horizon, exact_tangent=exact_tangent)

    def update_prefix(self, w, v, codes, horizon, *, exact_tangent=False):
        """Codes are integer parts of the normalized returns divided by the grid."""
        d, n = self.b.shape
        eps = F(1, 256*horizon)
        step = grid_at_most(eps/(8*(n+1)*(1+96*n)))
        prefix = grid_at_most(F(1, d*horizon*(horizon+1)))
        if (len(codes) != d or min(codes) < 0 or max(codes) > 1/prefix
                or max(codes)+1 < 1/prefix or any(int(c) != c for c in codes)):
            raise ValueError("codes must be binary prefixes of a row with maximum one")
        used = np.array([min(F(1), (int(c)+1)*prefix) for c in codes], dtype=object)
        z = used/(w @ used)-1
        metrics = zeros((d,n+1,n+1))
        metrics[:,:n,:n] = self.metrics
        metrics[:,-1,-1] = 2+z
        expanded = State(self.c-z, np.column_stack((self.b,z)), metrics)
        origin = np.append(v,F(0))
        _, metric, mo, mixed, _, _, primal = expanded.local(w, origin)
        q, normal = (exact_tangent_basis(metric,mixed,horizon) if exact_tangent
                     else rational_basis(metric,mixed,eps))
        # Exact residual check in physical coordinates, without Cholesky factors.
        ai_normal = inverse(metric) @ normal
        residual = mixed.T @ ai_normal
        eta2 = (residual @ inverse(primal) @ residual)/(normal @ ai_normal)
        if exact_tangent and any(residual):
            raise ArithmeticError("exact tangent was lost")
        if not exact_tangent and (eta2 > (eps/1000)**2 or not np.array_equal(q.T @ q, eye(n))):
            raise ArithmeticError("inadmissible hyperplane")
        c = expanded.c+expanded.b @ origin-(mo @ origin)/2
        b = (expanded.b-mo) @ q
        ms = q.T @ metrics @ q
        return rounded_vertices(c,b,ms,step), eta2


def portfolios(d, *, normalized_prefixes=False, exact_tangent=False, bordered_oracle=False):
    """Yield the next rational portfolio before receiving each realized row.

    With normalized_prefixes=True, send integer prefix codes with grid
    grid_at_most(1/[dH(H+1)]) in an active nonuniform epoch of length H.
    In uniform epochs the returned row is ignored. Epochs start at length 2.
    """
    if d < 1:
        raise ValueError("at least one asset required")
    uniform = np.full(d, F(1, d), dtype=object)
    horizon = 2
    while True:
        if d == 1 or d > horizon:
            for _ in range(horizon):
                yield uniform.copy()
        else:
            state = State.initial(d)
            for _ in range(horizon):
                w, v, _ = state.solve(horizon,bordered_oracle=bordered_oracle)
                row = yield w.copy()
                if normalized_prefixes:
                    state, _ = state.update_prefix(w, v, row, horizon, exact_tangent=exact_tangent)
                else:
                    state, _ = state.update(w, v, row, horizon, exact_tangent=exact_tangent)
        horizon *= horizon


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser()
    parser.add_argument("--exact-tangent", action="store_true",
                        help="use a rational basis of the exact retained hyperplane")
    parser.add_argument("--bordered-oracle", action="store_true",
                        help="evaluate gradients using column-replaced determinants")
    args = parser.parse_args()
    for d, horizon in [(2,4),(3,3)]:
        state = State.initial(d)
        counts = []
        for t in range(horizon):
            w, v, k = state.solve(horizon,bordered_oracle=args.bordered_oracle)
            row = [F(j == t % d) for j in range(d)]
            state, eta2 = state.update(w, v, row, horizon, exact_tangent=args.exact_tangent)
            counts.append(k)
        width = max(max(x.numerator.bit_length(), x.denominator.bit_length())
                    for arr in [state.c,state.b,state.metrics] for x in arr.flat)
        print(f"d={d} T={horizon}, cuts={counts}, final coefficient width={width} bits",
              flush=True)

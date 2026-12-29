"""Numerical reference for the saddle-volume proof. Requires Python 3 and NumPy."""
from dataclasses import dataclass
import numpy as np

LAM = 169
MU = 32


@dataclass
class State:
    chart: np.ndarray
    c: np.ndarray
    b: np.ndarray
    m: np.ndarray
    lam: float = LAM

    @classmethod
    def initial(cls, d, lam=LAM):
        chart = np.linalg.qr(np.eye(d)[:, :-1] - np.eye(d)[:, -1:])[0]
        return cls(chart, np.zeros(d), chart.copy(),
                   np.tile(np.eye(d-1), (d, 1, 1)), lam)

    def weights(self, x):
        return 1/len(self.c) + self.chart @ x

    def data(self, x, v):
        w = self.weights(x)
        metric = np.einsum("i,ijk->jk", w, self.m)
        dm = np.einsum("ij,ikl->jkl", self.chart, self.m)
        jac = self.b.T @ self.chart - np.einsum("jkl,l->kj", dm, v)
        lift = np.linalg.solve(metric, jac)
        rel = self.chart / w[:, None]
        k = self.lam * rel.T @ rel + jac.T @ lift
        return w, metric, dm, lift, rel, k

    def evaluate(self, x, v):
        w = self.weights(x)
        metric = np.einsum("i,ijk->jk", w, self.m)
        mv = self.m @ v
        jac = (self.b-mv).T @ self.chart
        lift = np.linalg.solve(metric,jac)
        rel = self.chart/w[:,None]
        k = self.lam*rel.T@rel+jac.T@lift
        bv = self.b @ v
        mvv = mv @ v
        fx = self.chart.T @ (self.c + bv - .5*mvv)
        fv = w @ self.b - metric @ v
        invk = np.linalg.inv(k)
        price_lev = np.einsum("ij,jk,ik->i", rel, invk, rel)
        lift_inv = lift @ invk
        vertex_trace = np.einsum("ikl,kl->i", self.m, lift_inv @ lift.T)
        vx = -self.lam*(rel.T @ price_lev) - .5*(self.chart.T @ vertex_trace)
        vv = -np.einsum("ikl,il->k", self.m, self.chart @ lift_inv.T)
        value = (w @ (self.c+bv-.5*mvv) - self.lam*np.log(w).sum()
                 + .5*MU*np.linalg.slogdet(k)[1])
        return value, fx-self.lam*rel.sum(axis=0)+MU*vx, fv+MU*vv

    def append(self, x, row):
        gain = self.weights(x) @ row
        z = row/gain-1
        d, n = self.b.shape
        m = np.zeros((d, n+1, n+1))
        m[:, :-1, :-1] = self.m
        m[:, -1, -1] = 2+z
        return State(self.chart, self.c-np.log(gain)-z,
                     np.column_stack((self.b,z)), m, self.lam)

    def restrict(self, origin, q):
        mo = self.m @ origin
        c = self.c + self.b @ origin - .5*(mo @ origin)
        return State(self.chart, c, (self.b-mo) @ q, q.T @ self.m @ q,
                     self.lam)


def basis(lift):
    """Complete the numerical column span deterministically."""
    m, n = lift.shape
    cols = []
    for candidate in np.column_stack((lift, np.eye(m))).T:
        v = candidate.copy()
        for _ in range(2):
            for u in cols:
                v -= u*(u @ v)
        length = np.linalg.norm(v)
        if length > 1e-12*max(1, np.linalg.norm(candidate)):
            cols.append(v / length)
        if len(cols) == n:
            return np.column_stack(cols)
    raise AssertionError("basis completion failed")


def tolerant_basis(metric, jac, full_k, budget):
    """Return an orthonormal physical basis and the discarded whitened residual."""
    lower = np.linalg.cholesky(metric)
    primal = np.linalg.cholesky(full_k)
    mixed = np.linalg.solve(primal, np.linalg.solve(lower, jac).T).T
    work = mixed.copy()
    m, n = mixed.shape
    if m != n+1 or budget <= 0:
        raise ValueError("expected codimension one and positive budget")
    transform = np.eye(m)
    for j in range(n):
        tail = work[j:, j].copy()
        length = np.linalg.norm(tail)
        if length <= budget/np.sqrt(n):
            continue
        tail[0] += np.copysign(length, tail[0])
        tail /= np.linalg.norm(tail)
        for block in (work[j:, j:], transform[j:, :]):
            block -= 2*np.outer(tail, tail @ block)
    normal = transform[-1]
    physical = lower @ normal
    physical /= np.linalg.norm(physical)
    physical[-1] += np.copysign(1., physical[-1])
    physical /= np.linalg.norm(physical)
    q = np.eye(m)[:, :n] - 2*np.outer(physical, physical[:n])
    return q, np.linalg.norm(mixed.T @ normal)


def tolerance_checks(seed=21409):
    """Force nonzero discarded columns, then run the stated trading update."""
    rng = np.random.default_rng(seed)
    max_ratio = max_error = max_slope_error = 0.
    skipped = 0
    for i in range(160):
        n = 1+i%8
        a = rng.normal(size=(n+1, n+1))
        metric = np.eye(n+1)+a @ a.T
        jac = rng.normal(size=(n+1, n))
        # Inflated budgets in alternate cases make the squared volume loss resolvable.
        budget = .04 if i%2 else 1/(256*48*1000)
        jac[:, 0] *= budget/(2*np.sqrt(n))
        if i%7 == 0:
            jac[:] = 0.
        full_k = np.eye(n)+jac.T @ np.linalg.solve(metric,jac)
        q, eta = tolerant_basis(metric, jac, full_k, budget)
        reduced_jac = q.T @ jac
        small_k = np.eye(n)+reduced_jac.T @ np.linalg.solve(q.T @ metric @ q, reduced_jac)
        drop = .5*(np.linalg.slogdet(full_k)[1]-np.linalg.slogdet(small_k)[1])
        error = abs(drop + .5*np.log1p(-eta**2))
        assert eta <= budget+1e-13 and error < 2e-12
        np.testing.assert_allclose(q.T @ q, np.eye(n), atol=1e-13)
        # Differentiate the full/reduced systems with a fixed physical hyperplane.
        adj = rng.normal(size=metric.shape)
        dm = (adj+adj.T)/2
        dj = rng.normal(size=jac.shape)
        v = np.linalg.solve(metric, jac)
        vq = q @ np.linalg.solve(q.T @ metric @ q, reduced_jac)
        normal = np.linalg.qr(q, mode="complete")[0][:, -1]
        dual_normal = np.linalg.solve(metric, normal)
        rho = normal @ dual_normal
        c = jac.T @ dual_normal
        dc = (dj-dm @ v).T @ dual_normal
        drho = -dual_normal @ dm @ dual_normal
        def metric_slope(lift):
            cross = dj.T @ lift
            return cross + cross.T - lift.T @ dm @ lift
        dk = metric_slope(v)
        ki_c = np.linalg.solve(full_k, c)
        u = c @ ki_c/rho
        du = (2*dc @ ki_c - ki_c @ dk @ ki_c-u*drho)/rho
        observed = .5*(np.trace(np.linalg.solve(full_k, dk))
                       - np.trace(np.linalg.solve(small_k, metric_slope(vq))))
        max_slope_error = max(max_slope_error, abs(observed-du/(2*(1-u))))
        assert abs(observed-du/(2*(1-u))) < 2e-12
        max_ratio = max(max_ratio, eta/budget)
        max_error = max(max_error, error)
        skipped += int(eta > 1e-12)
    state = State.initial(4)
    horizon = 48
    budget = 1/(256*horizon*1000)
    eps = 1/(256*horizon)
    worst_gap = 0.
    for t in range(horizon):
        p, v, gap = solve(state, horizon)
        w = state.weights(p)
        row = np.ones(4) if t%3 == 0 else np.eye(4)[np.argmin(w)]
        old = state.evaluate(p, v)[0]
        augmented = state.append(p, row)
        origin = np.r_[v, 0.]
        _, metric, _, lift, _, full_k = augmented.data(p, origin)
        q, eta = tolerant_basis(metric, metric @ lift, full_k, budget)
        assert eta <= budget+1e-13
        state = augmented.restrict(origin, q)
        x, y, next_gap = solve(state, horizon)
        # Values are evaluated at approximate saddles, with their reported residuals.
        assert old-np.log(w @ row)-state.evaluate(x, y)[0] <= 3*eps+2*eps**2
        worst_gap = max(worst_gap,gap,next_gap)
    print(f"tolerance: 160 pencils, {skipped} resolved nonzero residuals, "
          f"max residual/budget {max_ratio:.4g}, max volume error {max_error:.3g}, "
          f"max gradient error {max_slope_error:.3g}; "
          f"48 trading rounds, max saddle residual {worst_gap:.3g}")


def solve(state, horizon):
    """Finite-difference Newton for replay; accept only on the two paper residuals."""
    d, n = state.b.shape
    a = 1/(d*(horizon+1))
    limit = 1/(256*horizon)
    point = np.zeros(2*n)
    def operator(q):
        _, gx, gv = state.evaluate(q[:n], q[n:])
        return np.r_[gx, -gv]
    for _ in range(32):
        x, v = point[:n], point[n:]
        f = operator(point)
        gap = f[:n] @ x - (1-d*a)*np.min(state.chart @ f[:n])
        residual = max(gap, np.linalg.norm(f[n:]))
        if residual <= limit:
            return x, v, residual
        eye = np.eye(2*n)
        jac = np.column_stack([(operator(point+1e-6*u)-operator(point-1e-6*u))/2e-6
                               for u in eye])
        step = np.linalg.solve(jac, f)
        for j in range(45):
            trial = point - step/(2**j)
            if np.min(state.weights(trial[:n])) >= a and np.linalg.norm(operator(trial)) < np.linalg.norm(f):
                point = trial
                break
        else:
            raise ArithmeticError("failed Newton line search")
    raise ArithmeticError("failed saddle residual")


def replay(d, horizon, stream):
    state = State.initial(d)
    max_metric = max_derivative = max_gap = max_miss = 0.
    logwealth = 0.
    for t in range(horizon):
        x, v, gap = solve(state, horizon)
        w = state.weights(x)
        row = stream(t, w)
        row = row / max(row)
        logwealth += np.log(w @ row)
        enlarged = state.append(x, row)
        origin = np.r_[v,0.]
        _, _, _, lift, _, full_k = enlarged.data(x, origin)
        q = basis(lift)
        post = enlarged.restrict(origin, q)
        zero = np.zeros(d-1)
        small_k = post.data(x, zero)[-1]
        max_metric = max(max_metric, np.linalg.norm(small_k-full_k)/np.linalg.norm(full_k))
        old_value = state.evaluate(x, v)[0]
        _, ex, ev = enlarged.evaluate(x, origin)
        _, px, pv = post.evaluate(x, zero)
        max_derivative = max(max_derivative, np.max(abs(q.T @ ev-pv)),
                             np.max(abs(ex-px)))
        px2, pv2, postgap = solve(post, horizon)
        new_value = post.evaluate(px2, pv2)[0]
        max_miss = max(max_miss, old_value-np.log(w @ row)-new_value)
        max_gap = max(gap, postgap, max_gap)
        state = post
    assert max_metric < 1e-11 and max_derivative < 2e-7
    assert max_miss <= 2/(256*horizon)+2e-8
    print(f"d={d} T={horizon} gap={max_gap:.3g} metric={max_metric:.3g} "
          f"gradient={max_derivative:.3g} positive_step_miss={max_miss:.3g} "
          f"logwealth={logwealth:.6f}")


def geometry(seed=8719):
    """Verify the local two-sided bound using derivatives of an independent Gram form."""
    rng = np.random.default_rng(seed)
    minimum_slack = float("inf")
    fixed_rank_error = 0.
    for it in range(160):
        d = 2+it%7
        n = d-1
        # Smaller barrier coefficient gives larger, nontrivial volume derivatives.
        state = State.initial(d, lam=2.)
        a = rng.normal(size=(d,n,n))
        state.m = a.transpose(0,2,1) @ a + np.eye(n)
        state.b = rng.normal(size=(d,n))
        x = state.chart.T @ rng.dirichlet(np.ones(d)*3)
        v = rng.normal(size=n)
        if it%8 == 0:
            state.b = state.m @ v  # exactly rank-deficient in real arithmetic
        h, k = rng.normal(size=(2,n))
        w, m, dm, lift, rel, mat = state.data(x,v)
        dm_h = np.einsum("i,ijk->jk",h,dm)
        j = m @ lift
        dj = -np.einsum("jkl,l->kj", dm, k)
        me = np.linalg.inv(m)
        diff = dj - dm_h @ lift
        slope = rel @ h
        first = -2*state.lam*rel.T @ (slope[:,None]*rel) + dj.T @ lift + lift.T @ diff
        second = 6*state.lam*rel.T @ ((slope**2)[:,None]*rel) + 2*diff.T @ me @ diff
        kinv = np.linalg.inv(mat)
        curv = .5*(np.trace(kinv @ second) - np.trace(kinv @ first @ kinv @ first))
        slack = curv + k @ m @ k /state.lam
        minimum_slack = min(slack,minimum_slack)
        assert slack > -1e-8
        row = rng.uniform(size=d)
        expanded = state.append(x,row)
        origin = np.r_[v,0]
        ww = expanded.data(x,origin)[3]
        q = basis(ww)
        fixed_rank_error = max(fixed_rank_error, np.linalg.norm(ww-q @ (q.T @ ww)))
        small = expanded.restrict(origin,q)
        _, gx, gv = expanded.evaluate(x,origin)
        # Test the credit derivative against gradients of both full objectives.
        _, old_x, old_v = state.evaluate(x,v)
        g = state.chart.T @ row / (w @ row)
        u = np.linalg.solve(mat,g)
        s = g @ u
        lift_k = lift @ h
        y = (g @ h)/2
        r = np.sqrt(h @ mat @ h + 2*y*y)
        change_x = (gx-old_x+g)/MU
        change_v = (gv-np.r_[old_v,0])/MU
        # The updated gradient also gives an independent check of the
        # unwhitened determinant derivative for a general dual velocity.
        z = g @ h
        credit_derivative = (-(2+z/2)*s-u @ first @ u)/(2*(2+s))
        np.testing.assert_allclose(credit_derivative, change_x @ h + change_v @ np.r_[k,1.],
                                   rtol=2e-9, atol=2e-12)
        joint = change_x @ h + change_v @ np.r_[lift_k,y]
        assert abs(joint) <= np.sqrt(53)/8*s*r/np.sqrt(state.lam) + 1e-11
        dual_direction = np.r_[k,1.]
        dual_norm = np.sqrt(k @ m @ k + 2)
        assert abs(change_v @ dual_direction) <= np.sqrt(2+1/state.lam)*s*dual_norm/4 + 1e-11
        _, sx, sv = small.evaluate(x,np.zeros(n))
        np.testing.assert_allclose(sx,gx,atol=3e-8)
        np.testing.assert_allclose(sv,q.T@gv,atol=3e-8)
        # Independent fourth-order finite difference for the volume itself.
        delta = min(2e-4,.04/(1+max(abs(slope))))
        def volume(t):
            return .5*np.linalg.slogdet(state.data(x+t*h,v+t*k)[-1])[1]
        finite = (-volume(2*delta)+16*volume(delta)-30*volume(0)+16*volume(-delta)-volume(-2*delta))/(12*delta**2)
        np.testing.assert_allclose(curv,finite,rtol=3e-5,atol=5e-5)
    print(f"160 joint directions: minimum curvature slack {minimum_slack:.6g}, "
          f"maximum discarded tangent norm {fixed_rank_error:.3g}")


if __name__ == "__main__":
    geometry()
    tolerance_checks()
    replay(3,48,lambda t,w: np.eye(3)[np.argmin(w)])
    replay(4,64,lambda t,w: np.eye(4)[(t//16)%4])
    rng = np.random.default_rng(517)
    dense = rng.lognormal(0,2,(32,5))
    replay(5,32,lambda t,w: dense[t])


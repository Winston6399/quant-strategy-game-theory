"""Independent small-dimensional arithmetic checks for the curvature sampler."""

from dataclasses import dataclass
from math import ceil, exp, log, log1p, sqrt
from random import Random


LAM = 16384.0
MU = 16.0


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def coordinate_rows(d):
    return [tuple(float(i == j) for i in range(d)) for j in range(d)]


def chart_point(x):
    return (*x, 1 - sum(x))


def loss_gradient(row, x):
    gain = dot(row, chart_point(x))
    return -log(gain), [(row[-1] - r) / gain for r in row[:-1]]


def cholesky(matrix):
    n = len(matrix)
    lower = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            v = matrix[i][j] - dot(lower[i][:j], lower[j][:j])
            lower[i][j] = sqrt(v) if i == j else v / lower[j][j]
    return lower


def solve(lower, y):
    n = len(y)
    z = [0.0] * n
    for i in range(n):
        z[i] = (y[i] - dot(lower[i][:i], z[:i])) / lower[i][i]
    for i in reversed(range(n)):
        z[i] = (z[i] - sum(lower[k][i] * z[k] for k in range(i + 1, n))) / lower[i][i]
    return z


@dataclass(frozen=True)
class State:
    rows: tuple
    linear: tuple
    constant: float

    @classmethod
    def empty(cls, dimension):
        return cls((), (0.0,) * (dimension - 1), 0.0)

    def update(self, row, p, weight):
        value, g = loss_gradient(row, p)
        scale = 1 - weight
        return State(self.rows + (((row, weight),) if weight else ()),
                     tuple(a + scale * gi for a, gi in zip(self.linear, g)),
                     self.constant + scale * (value - dot(g, p)))


def evaluate(state, x):
    """Compressed objective and derivative. The fixed affine chart has d-1 coordinates."""
    n = len(x)
    data = [(r, LAM) for r in coordinate_rows(n + 1)] + list(state.rows)
    values = [(w, *loss_gradient(r, x)) for r, w in data]
    matrix = [[sum(w * g[i] * g[j] for w, _, g in values) for j in range(n)] for i in range(n)]
    lower = cholesky(matrix)
    volume = sum(log(lower[i][i]) for i in range(n))
    vg = [0.0] * n
    grad = list(state.linear)
    obj = state.constant + dot(state.linear, x) + MU * volume
    for weight, value, g in values:
        leverage = dot(g, solve(lower, g))
        obj += weight * value
        for i, gi in enumerate(g):
            vg[i] += weight * leverage * gi
            grad[i] += weight * gi
    return obj, [v + MU * z for v, z in zip(grad, vg)], lower, volume, vg, values


def historical_value(history, x):
    """Uncompressed, literal Bregman formula, plus an independent determinant for d<=3."""
    n = len(x)
    value = -LAM * sum(log(t) for t in chart_point(x))
    matrix = [[0.0] * n for _ in range(n)]
    for r, weight in [(r, LAM) for r in coordinate_rows(n + 1)] + [(r, k) for r, _, k in history]:
        a = dot(r, chart_point(x))
        for i in range(n):
            for j in range(n):
                matrix[i][j] += weight * (r[i] - r[-1]) * (r[j] - r[-1]) / a**2
    for row, p, weight in history:
        old = dot(row, chart_point(p))
        new = dot(row, chart_point(x))
        ratio = new / old
        tangent = -log(old) + 1 - ratio
        value += tangent + weight * (ratio - 1 - log(ratio))
    det = matrix[0][0] if n == 1 else matrix[0][0] * matrix[1][1] - matrix[0][1] ** 2
    return value + MU * log(det) / 2


def probability(s, horizon):
    # Smallest positive dyadic grid point at least s.
    ticks = 1 << (horizon - 1).bit_length()
    return max(1, ceil(s * ticks)) / ticks


def scalar_minimizer(derivative, lo, hi):
    if derivative(lo) >= 0:
        return lo
    if derivative(hi) <= 0:
        return hi
    for _ in range(53):
        mid = (lo + hi) / 2
        if derivative(mid) > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def min_point(state, floor):
    # In one tangent dimension the exact volume gradient is the third/second moment ratio.
    def df(x):
        p = (x, 1 - x)
        weighted = [(LAM, -1 / x), (LAM, 1 / (1 - x))]
        weighted.extend((k, (r[1] - r[0]) / dot(r, p)) for r, k in state.rows)
        hs = sum(k * g**2 for k, g in weighted)
        return state.linear[0] + sum(k * g for k, g in weighted) + MU * sum(k * g**3 for k, g in weighted) / hs
    return (scalar_minimizer(df, floor, 1 - floor),)


def simple_comparator(rows):
    def derivative(x):
        total = 0.0
        for a, b in rows:
            gain = x * a + (1 - x) * b
            if gain == 0:
                return float('-inf') if a > b else float('inf')
            total += (b - a) / gain
        return total
    x = scalar_minimizer(derivative, 0.0, 1.0)
    return (x,), sum(-log(x * a + (1 - x) * b) for a, b in rows)


def check_forest(rows, cap):
    horizon = len(rows)
    floor = 1 / (2 * (horizon + 1))
    comparator, offline = simple_comparator(rows)
    stats = dict(paths=0, total_probability=0., expected_regret=0., expected_resets=0.,
                 history_gap=0., tower_gap=0., stability_violation=0., local_radius=0.,
                 worst_path_regret=float('-inf'), best_path_regret=float('inf'))

    def visit(t, state, history, prob, incurred, resets):
        if t == horizon:
            regret = incurred - offline
            stats['paths'] += 1
            stats['total_probability'] += prob
            stats['expected_regret'] += prob * regret
            stats['expected_resets'] += prob * resets
            stats['best_path_regret'] = min(stats['best_path_regret'], regret)
            stats['worst_path_regret'] = max(stats['worst_path_regret'], regret)
            return
        row = rows[t]
        p = min_point(state, floor)
        value, g = loss_gradient(row, p)
        old_obj, _, lower, old_v, _, _ = evaluate(state, p)
        s = dot(g, solve(lower, g))
        q = probability(s, horizon)
        probe = (.311,)
        ell_probe, _ = loss_gradient(row, probe)
        mean_surrogate = 0.0
        mean_step = 0.0
        for hit, branch in ((False, 1 - q), (True, q)):
            if branch == 0:
                continue
            weight = 1 / q if hit else 0
            updated = state.update(row, p, weight)
            new_history = history + ((row, p, weight),)
            nxt = min_point(updated, floor)
            next_obj = evaluate(updated, nxt)[0]
            new_obj, new_grad, _, new_v, _, _ = evaluate(updated, p)
            old_grad = evaluate(state, p)[1]
            b_squared = dot([new_grad[0] - old_grad[0]], solve(lower, [new_grad[0] - old_grad[0]]))
            delta = new_obj - next_obj
            stats['stability_violation'] = max(stats['stability_violation'], delta - b_squared)
            stats['local_radius'] = max(stats['local_radius'], abs(nxt[0] - p[0]) * lower[0][0])
            for x in (p, probe, nxt):
                error = abs(historical_value(new_history, x) - evaluate(updated, x)[0])
                stats['history_gap'] = max(stats['history_gap'], error)
            function_inc = historical_value(new_history, probe) - historical_value(history, probe)
            volume_inc = evaluate(updated, probe)[3] - evaluate(state, probe)[3]
            mean_surrogate += branch * (function_inc - MU * volume_inc)
            mean_step += branch * (value + old_obj - next_obj)
            assert abs(new_v - old_v - (log1p(s / q) / 2 if hit else 0)) < 2e-12
            reset = hit and len(updated.rows) == cap and t + 1 < horizon
            visit(t + 1, State.empty(2) if reset else updated, () if reset else new_history,
                  prob * branch, incurred + value, resets + int(reset))
        stats['tower_gap'] = max(stats['tower_gap'], abs(mean_surrogate - ell_probe))
        assert mean_step <= -s + 2e-9

    visit(0, State.empty(2), (), 1., 0., 0)
    assert abs(stats['total_probability'] - 1) < 2e-12
    assert stats['stability_violation'] < 1e-9 and stats['local_radius'] < 1
    assert stats['history_gap'] < 2e-8 and stats['tower_gap'] < 1e-9
    return comparator[0], stats


def check_matrix_geometry():
    rng = Random(47)
    state, history = State.empty(3), ()
    maxima = dict(volume_gradient=0., gradient_fd=0., history_value=0., local_deficit=0.,
                  conditional_norm_excess=0.)
    for t in range(32):
        p = tuple(rng.uniform(.21, .36) for _ in range(2))
        row = tuple(rng.uniform(.01, 1.6) for _ in range(3))
        if t % 6 == 0:
            row = coordinate_rows(3)[(t // 6) % 3]
        _, g = loss_gradient(row, p)
        _, _, lower, _, old_vg, terms = evaluate(state, p)
        v = solve(lower, g)
        s = dot(g, v)
        q = probability(s, 2**17)
        upd = state.update(row, p, 1 / q)
        _, _, _, _, new_vg, _ = evaluate(upd, p)
        mix = [sum(w * dot(v, gi)**2 * gi[i] for w, _, gi in terms) / s for i in range(2)]
        form = [s / (s + q) * (gi - mi) for gi, mi in zip(g, mix)]
        actual = [a - b for a, b in zip(new_vg, old_vg)]
        maxima['volume_gradient'] = max(maxima['volume_gradient'], *(abs(a - b) for a, b in zip(form, actual)))
        hit_grad = [a + MU * b for a, b in zip(g, actual)]
        mean_norm = (1 - q) * s + q * dot(hit_grad, solve(lower, hit_grad))
        maxima['conditional_norm_excess'] = max(maxima['conditional_norm_excess'], mean_norm - 17 * s / 8)
        for i in range(2):
            step = 1e-5
            hi, lo = list(p), list(p)
            hi[i] += step
            lo[i] -= step
            fd = ((evaluate(upd, hi)[3] - evaluate(state, hi)[3]) -
                  (evaluate(upd, lo)[3] - evaluate(state, lo)[3])) / (2 * step)
            maxima['gradient_fd'] = max(maxima['gradient_fd'], abs(fd - actual[i]))
        # Check the old log curvature lower bound in both tangent directions jointly.
        raw = [rng.uniform(-1, 1) for _ in p]
        length = sqrt(sum(w * dot(gi, raw)**2 for w, _, gi in terms))
        y = [a * .9 / length for a in raw]
        log_change = sum(w * (-log1p(-dot(gi, y)) - dot(gi, y)) for w, _, gi in terms)
        bound = .5 * (128 / 129)**2 * .9**2
        maxima['local_deficit'] = max(maxima['local_deficit'], bound - log_change)
        # Stress both outcomes with likelihood-independent choices in this algebra check.
        k = 1 / q if t % 7 == 0 else 0
        state = state.update(row, p, k)
        history += ((row, p, k),)
        maxima['history_value'] = max(maxima['history_value'], abs(historical_value(history, p) - evaluate(state, p)[0]))
    assert maxima['volume_gradient'] < 2e-12 and maxima['gradient_fd'] < 3e-7
    assert maxima['history_value'] < 2e-8 and maxima['local_deficit'] == 0
    assert maxima['conditional_norm_excess'] == 0
    return maxima


if __name__ == '__main__':
    market = [(1., 0.), (.1, 1.), (1., .2), (.4, 1.), (1., 1.), (1., .12), (.01, 1.), (1., .18)]
    for cap in (10**8, 2):
        print('cap', cap, 'BCRP and exhaustive check', check_forest(market, cap))
    print('matrix geometry', check_matrix_geometry())

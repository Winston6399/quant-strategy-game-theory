"""One-step portfolio algorithm. Standard-library reference using binary64."""
from math import ceil, log, sqrt
from random import Random

from check import LAM, MU, State, chart_point, dot, evaluate, loss_gradient, solve


class Portfolio:
    def __init__(self, dimension, horizon, seed=None):
        if horizon < dimension or dimension < 2:
            raise ValueError("this implementation covers 2 <= dimension <= horizon")
        self.dimension = dimension
        self.horizon = horizon
        self.rng = Random(seed)
        self.uniform = (1.0 / dimension,) * (dimension - 1)
        self.x = self.uniform
        self.state = State.empty(dimension)
        a = 1 / (dimension * (1 + horizon))
        bias = (LAM * dimension * log(1 / a)
                + MU / 2 * (dimension - 1) * log((2 * horizon**2 + LAM) / a**2))
        self.cap = ceil(2 * bias)
        self.bits = (horizon - 1).bit_length()
        self.steps = 0

    def weights(self):
        alpha = 1 / (self.horizon + 1)
        return tuple((1 - alpha) * z + alpha / self.dimension for z in chart_point(self.x))

    def observe(self, row):
        if self.steps == self.horizon:
            raise ValueError("announced horizon exhausted")
        if len(row) != self.dimension or min(row) < 0 or max(row) <= 0:
            raise ValueError("provide a nonnegative, nonzero return vector")
        scale = max(row)
        normalized = tuple(z / scale for z in row)
        boost = sum(normalized) / (self.dimension * self.horizon)
        internal = tuple(z + boost for z in normalized)
        _, g = loss_gradient(internal, self.x)
        _, old_grad, old_factor, *_ = evaluate(self.state, self.x)
        s = max(0., dot(g, solve(old_factor, g)))
        ticks = 1 << self.bits
        threshold = max(1, ceil(ticks * s))
        hit = self.rng.getrandbits(self.bits) < threshold
        self.state = self.state.update(internal, self.x, ticks / threshold if hit else 0.)
        self.steps += 1
        old_error = sqrt(max(0., dot(old_grad, solve(old_factor, old_grad))))
        if len(self.state.rows) == self.cap:
            self.state = State.empty(self.dimension)
            self.x = self.uniform
            return hit, old_error, 0.
        _, grad, factor, *_ = evaluate(self.state, self.x)
        direction = solve(factor, grad)
        post_error = sqrt(max(0., dot(grad, direction)))
        self.x = tuple(x - h for x, h in zip(self.x, direction))
        return hit, old_error, post_error


def exercise():
    class EveryHit:
        def getrandbits(self, bits):
            return 0

    for forced in (False, True):
        rng = Random(731)
        trader = Portfolio(5, 512, seed=193)
        if forced:
            trader.cap = 17  # Reduced cap only to exercise reset handling.
            trader.rng = EveryHit()
        last_post = None
        hits = resets = 0
        minimum = 1.
        worst = 0.
        for t in range(trader.horizon):
            row = ([int(i == t % 5) for i in range(5)] if t % 2
                   else [10 ** rng.uniform(-6, 0) for _ in range(5)])
            w = trader.weights()
            minimum = min(minimum, min(w))
            assert abs(sum(w) - 1.) < 1e-12 and min(w) > 0.
            hit, before, after = trader.observe(row)
            hits += hit
            resets += hit and not trader.state.rows
            if last_post is not None:
                worst = max(worst, before - last_post / 16)
            assert before <= .25 and after < .5 and worst < 2e-10
            last_post = after
        print(f"forced={forced}, 512 trades, {hits} hits, {resets} resets, "
              f"minimum weight {minimum:.8f}, maximum positive contraction defect {worst:.3g}")


if __name__ == "__main__":
    exercise()

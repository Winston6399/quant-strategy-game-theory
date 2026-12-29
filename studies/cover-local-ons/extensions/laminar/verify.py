"""Exact checks of the hierarchy identities. Python 3.10+; no dependencies."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial, prod
from random import Random


def crosses(a, b):
    return bool(a & b) and a & b not in (a, b)


def branches(d, sets):
    root = (1 << d) - 1
    nodes = set(sets) | {root} | {1 << i for i in range(d)}
    children = {node: [] for node in nodes}
    for node in nodes - {root}:
        parent = min((b for b in nodes if b != node and node & b == node),
                     key=int.bit_count)
        children[parent].append(node)
    return root, children


def prediction(d, counts, extra=(), active=None, prior=F(1)):
    root, children = branches(d, set(counts) | set(extra))
    weights = [F(0)] * d

    pending = [(root, F(1))]
    while pending:
        node, mass = pending.pop()
        kids = children[node]
        if not kids:
            weights[node.bit_length()-1] = mass
            continue
        scores = {b: prior*b.bit_count() + sum(n for s, n in counts.items()
                                                if s & b == s) for b in kids}
        total = sum(scores.values())
        probs = {b: v/total for b, v in scores.items()}
        if active and node in active:
            probs = active[node]
            assert set(probs) == set(kids)
        for b in kids:
            pending.append((b, mass*probs[b]))
    return weights


def integral(rows, d):
    # Independent uniform-prior simplex integral by monomial expansion.
    coeff = Counter({(0,)*d: 1})
    for mask in rows:
        nxt = Counter()
        for alpha, value in coeff.items():
            for i in range(d):
                if mask & (1 << i):
                    beta = list(alpha)
                    beta[i] += 1
                    nxt[tuple(beta)] += value
        coeff = nxt
    numerator = sum(n * prod(factorial(v) for v in alpha)
                    for alpha, n in coeff.items())
    return F(numerator*factorial(d-1), factorial(d+len(rows)-1))


def verified_stream(stream, d):
    counts = Counter()
    wealth = F(1)
    pairs = 0
    D = len(stream)+d
    for s in stream:
        rows = list(counts.elements())
        w = prediction(d, counts)
        z = integral(rows, d)
        assert w == [integral(rows+[1 << i], d)/z for i in range(d)]
        wealth *= sum(v for i, v in enumerate(w) if s & (1 << i))
        conflict = next((a for a in sorted(counts) if crosses(a, s)), None)
        if conflict is None:
            counts[s] += 1
        else:
            pairs += 1
            counts[conflict] -= 1
            if not counts[conflict]:
                del counts[conflict]
        assert wealth * D**(2*pairs) >= integral(list(counts.elements()), d)
    return pairs


def late_discovery():
    # Full oracle tree versus the same learner seeing only revealed nodes.
    d, root = 8, 255
    partition = {255: (15,240), 15: (3,12), 240: (48,192),
                 3: (1,2), 12: (4,8), 48: (16,32), 192: (64,128)}
    complete = set(partition) | {1 << i for i in range(d)}
    rng = Random(217)
    counts, active, extra = Counter(), {}, set()
    for t in range(200):
        w = prediction(d, counts, extra, active, F(1,d))
        assert w == prediction(d, counts, complete, active, F(1,d))
        # Start with leaves and send contrasts on deeper nodes before parents.
        node = (1 << (t % d)) if t < 16 else rng.choice(sorted(complete))
        soft = node in partition and t % 3 != 0
        if soft:
            a,b = partition[node]
            extra.update((a,b))
            rate = rng.randrange(1,100)
            returns = [rate*int(bool(a & (1 << i)))+int(bool(b & (1 << i)))
                       for i in range(d)]
        else:
            returns = [int(bool(node & (1 << i))) for i in range(d)]
        mass = sum(w[i] for i in range(d) if node & (1 << i))
        path_gain = F(1)
        ancestor = root
        while ancestor != node:
            child = next(c for c in partition[ancestor] if c & node == node)
            def subtree(s):
                return sum(w[i] for i in range(d) if s & (1 << i))
            path_gain *= subtree(child)/subtree(ancestor)
            ancestor = child
        assert path_gain == mass
        if soft:
            left_mass = sum(w[i] for i in range(d) if a & (1 << i))
            path_gain *= (rate*left_mass+mass-left_mass)/mass
            # Exogenous overrides isolate the algebra from the local solver.
            q = F(rng.randrange(1,100),101)
            active[node] = {a:q,b:1-q}
        assert path_gain == sum(x*y for x,y in zip(w, returns))
        counts[node] += 1


if __name__ == "__main__":
    for sequence in product(range(1,8), repeat=4):
        verified_stream(sequence, 3)
    late_discovery()
    print("2401 indicator streams and 200 late-discovery rounds passed")

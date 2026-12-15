"""Exact checks for queue-only service on parallel two-link routes.

The physical chain at the end has no redraw flag or receipt. All transition
matrices and limiting means below are evaluated with integers and fractions.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from math import comb, gcd, prod


def rates(d, u, v):
    a = u * (1 - v)
    theta = a / (a + v)
    z = 1 - theta * v
    score = u * (1 - z**d) + u * v * (z**d - theta**d) / (1 - a)
    return theta, score


def genie(d, u, v):
    """Enumerate all old queues, hidden bits and post-test observation cells."""
    a = u * (1 - v)
    theta, target = rates(d, u, v)
    weights = (u, v) * d
    draws = [(bits, prod(p if bit else 1-p for p, bit in zip(weights, bits)))
             for bits in product((0, 1), repeat=2*d)]
    value = 0
    g = {}
    end_law = defaultdict(Q)
    for q in product((0, 1), repeat=d):
        prior = prod(theta if i else 1-theta for i in q)
        rows = defaultdict(lambda: [Q(0)] * d)
        for x, w in draws:
            after = tuple((q[i] | x[2*i]) * (1 - x[2*i+1]) for i in range(d))
            end_law[after] += prior*w
            row = rows[after]
            for i in range(d):
                if x[2*i] and x[2*i+1]:
                    row[i] += w
        for after, row in rows.items():
            choice = max(range(d), key=lambda i: (1-after[i], q[i]))
            assert row[choice] == max(row)
        k = sum(q)
        g[k] = sum(map(max, rows.values()))
        assert g[k] == u * (1 - (1-v)**k) + (1-v)**k*u*v*(1-a**(d-k))/(1-a)
        value += prior*g[k]
    assert value == target
    for q, mass in end_law.items():
        assert mass == prod(theta if i else 1-theta for i in q)
    for k in range(d):
        assert g[k+1]-g[k] == u*v*(1-v)**k*(1-v-a)*(1-a**(d-k-1))/(1-a) >= 0
    assert sum(comb(d,k)*theta**k*(1-theta)**(d-k)*g[k] for k in g) == target
    return value


def epoch(x, q, priority, probe):
    """Two slots. Update priority only on a visible full-to-empty change."""
    admissions = 0
    for slot in range(2):
        old = q
        if probe:
            i = slot
        elif q == 3:
            i = None
        else:
            i = priority if not (q >> priority & 1) else 1-priority
        if i is not None and not (q >> i & 1) and x >> (2*i) & 1:
            admissions += 1
            q |= 1 << i
        for j in (0, 1):
            if x >> (2*j+1) & 1:
                q &= ~(1 << j)
        change = old & ~q
        if change:
            priority = 0 if change & 1 else 1
    return (x, q, priority), admissions


def multiply(a, b):
    rows = [[(j, v) for j, v in enumerate(row) if v] for row in b]
    out = [[0] * len(a) for _ in a]
    for i, row in enumerate(a):
        for k, t in enumerate(row):
            if t:
                for j, v in rows[k]:
                    out[i][j] += t*v
    return out


def invariant(block, scale):
    """Fraction-free elimination for a stationary row of the integer block."""
    n = len(block)-1
    a = [[row[j] - scale*(i == j) for i, row in enumerate(block[:-1])] + [0]
         for j in range(n-1)] + [[1] * (n+1)]
    for k in range(n-1):
        pivot = next(i for i in range(k, n) if a[i][k])
        a[pivot], a[k] = a[k], a[pivot]
        p = a[k][k]
        for i in range(k+1, n):
            c = a[i][k]
            if not c:
                continue
            h = gcd(p, c)
            u, v = p // h, c // h
            row = [u*x-v*y for x,y in zip(a[i][k+1:], a[k][k+1:])]
            h = gcd(*row)
            a[i][k:] = [0] + [x // h for x in row]
    pi = [Q(0)] * n
    for k in reversed(range(n)):
        pi[k] = (Q(a[k][-1]) - sum(a[k][i]*pi[i] for i in range(k+1,n)))/a[k][k]
    assert min(pi) >= 0 and sum(pi) == 1
    assert all(sum(row[j]*w for row,w in zip(block,pi)) == scale*pi[j]
               for j in range(n))
    return pi


def physical(period):
    """Fair bits, r=period^-2. One probe epoch then period-1 ordinary epochs."""
    states = sorted({epoch(*s)[0] for s in product(range(16),range(4),range(2),range(2))})
    n = len(states)
    scale = 16*period**2

    def operator(probe):
        # Final column accumulates admissions. Last row carries that tally.
        op = [[0] * (n+1) for _ in range(n+1)]
        op[n][n] = scale
        for row, (old, q, h) in zip(op, states):
            for x in range(16):
                w = 1 + (scale-16)*(old == x)
                end, admitted = epoch(x, q, h, probe)
                row[states.index(end)] += w
                row[-1] += w*admitted
            assert sum(row[:-1]) == scale
        return op

    block, step = operator(True), operator(False)
    for _ in range(1, period):
        block = multiply(block, step)
    pi = invariant(block, scale**period)
    score = sum(p*row[-1] for p,row in zip(pi,block)) / (scale**period * 2*period)
    return n, score


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    fair = {}
    values = (Q(1,7), Q(1,2), Q(7,8))
    for d, u, v in product(range(1,5), values, values):
        score = genie(d, u, v)
        assert score <= u and score <= 1 - (1-u*v)**d
        if u == v == Q(1,2):
            fair[d] = score
    assert list(fair.values()) == [Q(1,4), Q(25,72), Q(169,432), Q(359,864)]
    rows = []
    previous = Q(0)
    for period in (2,4,8,16,32):
        n, score = physical(period)
        assert n == 56 and previous < score < fair[2]
        assert 0 < fair[2] - score < Q(1, 8*period)
        previous = score
        rows.append(dict(period=period, r=Q(1,period**2), states=n,
                         rate_floor_1e9=int(score * 10**9)))
    print(json.dumps(dict(fair=fair, physical=rows), indent=2, default=str))


if __name__ == "__main__":
    main()

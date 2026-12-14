"""Exact centered recency loss and rational enclosures at redraw rate c/E.

All losses here have units 32 * expected drops - 3 * epochs. The forward
check uses physical queues, routes, test dates and live masks. It never
uses the continuation classes or a truncated exponential.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import factorial
import json


A = F(11, 16)
B0, B1 = F(1829, 121), F(663, 3872)
D0, D1 = F(2225, 1331), F(19165, 42592)
F0, F1 = F(75, 968), F(975, 61952)


def exact(E, r):
    """Return 32 C_E - 3 E at redraw probability r, including r=0,1."""
    r = F(r)
    if not isinstance(E, int) or E < 1 or not 0 <= r <= 1:
        raise ValueError("Use a positive integer horizon and 0 <= r <= 1")
    if E == 1:
        return F(13)
    n, q = E - 2, 1 - A*r
    t = q**n
    v = n*r*t/q
    return (17 + 15*r + n*r*(B0 + r*B1)
            + (D0 + r*D1)*(1-t) - (F0 + r*F1)*v)


def limit(c, n=18):
    """Enclose the limit of 32 C_E - 3 E by two adjacent Taylor sums."""
    c = F(c)
    if not 0 <= c <= F(1, 4) or not isinstance(n, int) or n < 0:
        raise ValueError("Use 0 <= c <= 1/4 and a nonnegative integer order")
    u = t = F(1)
    for j in range(1, n+1):
        t *= -A*c/j
        u += t
    v = u - t*A*c/(n+1)
    base = 17 + B0*c + D0
    slope = D0 + F0*c
    return base - slope*max(u, v), base - slope*min(u, v)


def error(E, c):
    """Enclose the signed error exact(E,c/E) - L(c) for E >= 2."""
    c = F(c)
    if not 0 <= c <= F(1, 4) or not isinstance(E, int) or E < 2:
        raise ValueError("Use 0 <= c <= 1/4 and an integer E >= 2")
    lo = -F(139, 8)*c/E
    return lo, lo + F(5, 2)*c*c/E


# Unit weights of each mask on a redraw, in increasing bit order.
WEIGHTS = (1, 5, 5, 5, 5, 5, 5, 1)


@cache
def epoch(full, installed, tests, live):
    """Rank earlier test bits by date, with the newest bit highest."""
    loss = 0
    for _ in range(3):
        j = min(range(3), key=lambda k: (k in full, k != installed, -tests[k], k))
        if j != installed or j in full:
            loss += 1
        else:
            full = full | {j}
        installed = j
        # Ranking by (tested this slot, earlier test history) gives the
        # same order as storing the full binary history, including ties.
        pairs = [(k in full, rank) for k, rank in enumerate(tests)]
        ranks = sorted(set(pairs))
        tests = tuple(ranks.index(x) for x in pairs)
        full = frozenset(k for k in full if not live >> k & 1)
    return loss, (full, installed, tests)


def forward(E, r):
    """Yield physical-state values for all lengths 1 through E."""
    a, b = r.numerator, r.denominator
    before = {(frozenset(), 0, (0, 0, 0), z): w for z, w in enumerate(WEIGHTS)}
    total, den = 0, 1
    for e in range(1, E+1):
        assert sum(before.values()) == 32*den
        after = defaultdict(int)
        for state, mass in before.items():
            loss, dest = epoch(*state)
            total += mass*loss
            if e < E:
                after[(*dest, state[-1])] += mass*32*(b-a)
                for z, w in enumerate(WEIGHTS):
                    after[(*dest, z)] += mass*a*w
        yield F(total, den) - 3*e
        before = {s: w for s, w in after.items() if w}
        den *= 32*b
        total *= 32*b


def checks():
    assert 15 - 2*B0 - 2*A*D0 + 2*F0 == -F(139, 8)
    assert (1-A)*B1 >= F1 > 0
    assert D0*A*A*(1-A/4) >= 5*A*F0
    assert B1 + A*D1 + F(5, 2)*D0*A*A == F(38037, 15488) < F(5, 2)
    assert (D0+F0/4)*(A/4)**19 < F(1, 10**15)*factorial(19)
    size = 12
    for j in range(size):
        r = F(j, size-1)
        for e, value in enumerate(forward(size, r), 1):
            assert value == exact(e, r), (e, r, value, exact(e, r))
    samples = {}
    for j in range(17):
        c = F(j, 64)
        lo, hi = limit(c)
        assert 0 <= hi-lo <= F(1, 10**15)
        a, b = limit(c, 23)
        assert lo <= a <= b <= hi
        for e in [2, 3, 4, 10, 50, 256, 1024]:
            x = exact(e, c/e)
            u, v = error(e, c)
            assert u <= x-hi <= x-lo <= v
        if j in (0, 8, 16):
            samples[str(c)] = dict(limit=list(map(str, (lo, hi))),
                                   E4=str(exact(4, c/4)), error_E4=list(map(str, error(4, c))))
    return dict(status="pass", physical_values=size**2, max_epoch=size,
                error_checks=17*7, units="32 C_E - 3 E", samples=samples)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(json.dumps(checks(), sort_keys=True, indent=2))

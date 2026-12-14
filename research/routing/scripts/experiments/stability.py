"""Checks for the pathwise comparison of delayed optimal loss and recency."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import permutations, product
from math import factorial
import json

from rare_held import (A, B, C, DEAD, LANES, MASKS, STATES, W, WORDS,
                       epoch, event, first, limit as held_limit)
from rare_local import limit as queue_limit
from rare_crossing import isolate


def check_ties():
    """One plan per branch has zero charge difference and unchanged destinations."""
    plans = Counter()
    for s in STATES:
        for word in (WORDS if s == DEAD else [(s[-1],) * 3]):
            for m in (1, 2):
                masks = [y for y in MASKS if first(s[0] ^ y) == 2**(m-1)]
                winner = []
                for plan in product(LANES, repeat=3 if m == 1 else 1):
                    extra = 0
                    diff = []
                    for y in masks:
                        d, dest = event(s, word, y)
                        u, alt = event(s, word, y, plan)
                        extra += W[y]*(u-d)
                        if alt != dest:
                            diff.append((dest, alt))
                    if not extra and not diff:
                        winner.append(plan)
                    elif not extra:
                        plans['strict_continuation'] += 1
                    else:
                        assert extra > 0
                        plans['strict_immediate'] += 1
                assert len(winner) == 1
                plans['same'] += 1
    assert plans == dict(same=108, strict_immediate=1506, strict_continuation=6)
    return dict(plans)


def check_vacancies():
    checked = 0
    for q, i, j in product(MASKS, LANES, LANES):
        if i & q and q != 7:
            assert epoch(7, q, i, j) == epoch(7, 7, i, j) == (1, 0, j)
            checked += 1
    return checked


@cache
def recency(state, z):
    """Three epochs on a constant mask, settled by the third."""
    i, q, order = state
    total = 0
    for k in range(9):
        j = i if not q & i or q == 7 else next(j for j in order if not q & j)
        if i != j or q & j:
            total += 1
        else:
            q |= j
        i = j
        order = tuple(sorted(order, key=lambda j: not q & j))
        q &= ~z
        if k == 7:
            previous = total, (i, q, order)
    assert (total, (i, q, order)) == (previous[0] + (z == 0), previous[1])
    return total - 9*(z == 0), (i, q, order)


def check_recency():
    checked = 0
    for i, q, order, y in product(LANES, MASKS, permutations(LANES), MASKS):
        _, dest = recency((i, q, order), y)
        assert recency(dest, y) == (0, dest)
        checked += 1
    return checked


def start(z, order):
    settled = (z, 0, first(z)) if z else DEAD
    cost = int(not z & A) if z else -3
    drops, local = recency((A, 0, order), z)
    return cost - drops, settled, local


@cache
def redraw(held, local, y):
    loss, u = event(held, (held[-1],)*3, y)
    drops, v = recency(local, y)
    return loss - drops, u, v


def counts(n, order=LANES):
    states = Counter()
    for z, w in enumerate(W):
        states[start(z, order)] += w
    for k in range(n+1):
        rows = Counter()
        for (gap, held, local), mass in states.items():
            rows[gap] += mass
        assert sum(rows.values()) == 32**(k+1)
        assert max(map(abs, rows)) <= 1+13*k
        yield [sum(m for d, m in rows.items() if d < 0), rows[0],
               sum(m for d, m in rows.items() if d > 0),
               sum(-d*m for d, m in rows.items() if d < 0),
               sum(d*m for d, m in rows.items() if d > 0)]
        if k == n:
            break
        nxt = Counter()
        for (gap, held, local), mass in states.items():
            for y, w in enumerate(W):
                d, u, v = redraw(held, local, y)
                nxt[gap+d, u, v] += mass*w
        states = nxt


def bracket(x, y, digits=15):
    d = 10**digits
    lo = (x*d).__floor__()
    hi = (y*d).__ceil__()
    assert hi == lo + 1 and lo < d*x <= d*y < hi
    return [f"{i//d}.{i%d:0{digits}d}" for i in (lo, hi)]


def series(c, table):
    n = len(table)-1
    weights = [c**k/factorial(k) for k in range(n+1)]
    den = sum(weights)
    rem = c**(n+1)/factorial(n+1)/(1-c/(n+2))
    mag_rem = rem + 13*c*weights[n]/(1-c/(n+1))
    totals = [sum(w*u/32**(k+1) for k, (w, u) in enumerate(zip(weights, col)))
              for col in zip(*table)]
    return [den, *totals], [den+rem, *(x+rem for x in totals[:3]),
                             *(x+mag_rem for x in totals[3:])]


def enclose(lo, hi, table):
    lower, _ = series(lo, table)
    _, upper = series(hi, table)

    def ratio(a, b):
        return bracket(lower[a]/upper[b], upper[a]/lower[b])

    prob = dict(held_win=ratio(1, 0), tie=ratio(2, 0), queue_win=ratio(3, 0))
    cond = dict(held_win=ratio(4, 1), queue_win=ratio(5, 3))
    gap = lower[5]-upper[4], upper[5]-lower[4]
    bounds = [x/z for x in gap for z in (lower[0], upper[0])]
    return dict(probabilities=prob, conditional_margin=cond), (min(bounds), max(bounds))


def compare(c=F(1, 8), n=14):
    table = list(counts(n))
    early = [row[:3] for row in table[:3]]
    assert early == [[5, 27, 0], [40, 433, 551], [920, 7014, 24834]]
    alternate = [row[:3] for row in counts(2, (A, C, B))]
    assert alternate == [[5, 27, 0], [95, 383, 546], [1685, 6704, 24379]]
    assert F(55, 1024) > F(1, 90)
    lower = F(5, 32)-F(511, 4*1024)-F(23914, 32*32768)-F(1, 360)
    assert F(3, 4)*lower > F(1, 250)
    diagnostic, err = enclose(c, c, table)
    a, b = held_limit(c)
    u, v = queue_limit(c)
    assert 0 < err[0] <= (a-v)/32 <= (b-u)/32 <= err[1]
    crossing, err = enclose(*isolate(), table)
    assert err[0] < 0 < err[1]
    return dict(c=str(c), cap=n, by_redraws=early, alternate_acb=alternate, **diagnostic,
                expected_gap=bracket((a-v)/32, (b-u)/32), at_crossing=crossing)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(json.dumps(dict(status="pass", plans=check_ties(),
                          vacancies=check_vacancies(), recency=check_recency(),
                          diagnostic=compare()), sort_keys=True, indent=2))

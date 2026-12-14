"""Sharp long-run queue premium with an exact finite-horizon error.

The oracle never announces the current innovation before the three
decisions. In one class of outcomes it still withholds that flag at the
end. Each leaf verifies the posterior of every oracle message by polynomial
identities, even after commands the minimizing program would never make.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
import json

from fixed_early import STATES as PHYSICAL, switched

PORTS = (1, 2, 4)
MASKS = range(8)
W = (1, 5, 5, 5, 5, 5, 5, 1)
TAGS = tuple((i, j, k) for i, j, k in product(range(3), repeat=3) if j <= k)
STATES = TAGS + ((1, 2, 3), (2, 1, 3), (3, 1, 2))
INDEX = {s: n for n, s in enumerate(STATES)}
L, EXTRA = 3630, 964
A = (0, 0, 24672, 0, 15840, 39392, 0, 0, 15840, 0, 15840, 35280,
     24672, 15840, 39392, 15840, 35280, 59952, 15840, 15840, 15840)
Z = (0, 0, 14633, 0, 10487, 24412, 0, 0, 12560, 0, 8770, 25020,
     14633, 10487, 24412, 6473, 22847, 39653, 8948, 6651, 6651)


def indices(s, tag):
    return sum(b for b, v in zip(PORTS, s) if v == tag)


def index(q, live, old, unresolved):
    assert not q & live

    def label(b):
        if q & b:
            return 2
        if live & b:
            return 1
        return 3 if unresolved else 0

    return INDEX[label(old), *sorted(label(b) for b in PORTS if b != old)]


def compatible(q, live):
    return [x for x in MASKS if not x & q and x & live == live]


def times(w, v):
    return tuple(sum(w[i]*v[k-i] for i in range(len(w)) if 0 <= k-i < len(v))
                 for k in range(len(w)+len(v)-1))


def plus(w, v):
    return tuple(x+y for x, y in zip(w, v))


def prior(s):
    """Homogeneous weights on (a,b)=(1-2r,2r) with a+b=1.

    Each world stores old component, copy flag, current mask, live tags,
    and a quadratic numerator. Multiplying ordinary weights by a+b
    lets us check one cubic for both kinds of states.
    """
    q, live = indices(s, 2), indices(s, 1)
    worlds = []
    if 3 not in s:
        possible = compatible(q, live)
        mass = sum(W[x] for x in possible)
        for x in possible:
            worlds.append((0, True, x, live, times((1, 1), (64*W[x], 32*W[x]))))
        for x in MASKS:
            worlds.append((0, False, x, 0, times((1, 1), (0, mass*W[x]))))
        den = tuple(64*mass*k for k in (1, 2, 1))
    else:
        for old, part in ((7 ^ q, (64, 37)), (live, (0, 5))):
            worlds.append((old, True, old, old, times(part, (64, 32))))
            for x in MASKS:
                worlds.append((old, False, x, 0, times(part, (0, W[x]))))
        den = times((64, 42), (64, 64))
    assert tuple(map(sum, zip(*(row[-1] for row in worlds)))) == den
    assert STATES[index(q, live, 1, 3 in s)] == s
    return q, worlds, den


def message(s, tested, old, copied, mask, live):
    """Return the post-epoch message, live tags and ambiguity flag."""
    q0, live0 = indices(s, 2), indices(s, 1)
    pair = 7 ^ q0
    if 3 in s:
        uncertain = pair ^ live0
        if copied and not tested & uncertain:
            return 'keep', live0, True
        if old == pair and tested & pair == uncertain and mask in (pair, uncertain):
            return 'merge', uncertain, True
    elif s.count(1) == 2 and s.count(2) == 1:
        one = pair & tested
        if one.bit_count() == 1 and mask in (one, pair):
            return 'merge', one, True
    return (old, copied), live, False


def posterior(q, live, unresolved, mass):
    """The induced mask weights must be proportional to the claimed law."""
    if unresolved:
        assert q.bit_count() == live.bit_count() == 1
        assert set(mass) == {live, 7 ^ q}
        assert times(mass[live], (64, 37)) == times(mass[7 ^ q], (0, 5))
    else:
        possible = compatible(q, live)
        assert set(possible) == set(mass)
        first = possible[0]
        assert all(times(mass[x], (W[first],)) == times(mass[first], (W[x],))
                   for x in possible)


def verify(s):
    seen = Counter()

    def tree(n, q, old, tested, worlds):
        if n == 0:
            groups = defaultdict(dict)
            for comp, copied, x, live, w in worlds:
                key = message(s, tested, comp, copied, x, live)
                groups[key][x] = plus(groups[key].get(x, (0, 0, 0)), w)
            result = (0, 0, 0, 0)
            for (signal, live, unresolved), mass in groups.items():
                posterior(q, live, unresolved, mass)
                seen[signal if unresolved else 'ordinary'] += 1
                j = index(q, live, old, unresolved)
                weights = tuple(map(sum, zip(*mass.values())))
                result = plus(result, times(weights, (2*A[j], 2*Z[j]+3*EXTRA//2)))
            return result
        candidates = []
        for lane in PORTS:
            tests = q | (lane if old == lane else 0)
            y = int(lane == old and not q & lane)
            rejects = int(lane == old and bool(q & lane))
            groups = defaultdict(list)
            result = (0, 0, 0, 0)
            for comp, copied, x, live, w in worlds:
                after = tests & ~x
                cost = L*(after.bit_count()+rejects-y)-EXTRA*y
                result = plus(result, times(w, (0, cost)))
                groups[after].append((comp, copied, x, live | (tests & x), w))
            for after, branch in groups.items():
                result = plus(result, tree(n-1, after, lane, tested | tests, branch))
            candidates.append(result)
        # The controller sees the queue branch but no current flag.
        return tuple(map(min, zip(*candidates)))

    i = INDEX[s]
    q, worlds, den = prior(s)
    cost = tree(3, q, 1, 0, worlds)
    start = times(den, (2*A[i], 2*Z[i]))
    margins = tuple(x-y for x, y in zip(cost, start))
    assert min(margins) >= 0, (s, margins)
    return margins, seen


def matching_upper():
    """A direct upper bound under switched recency on all 81 physical states."""
    def outcome(s, x):
        q, i, _ = s
        dest, y, t = switched(q, i, x)
        return dest, L*(t-3*y)-EXTRA*y+3*EXTRA//2

    def copy(s):
        return outcome(s, s[-1])[0]

    def settled(s):
        q, i, z = s
        return q == 7 or bool(z & i)

    def fresh(s, value):
        return sum(W[x]*value(outcome(s, x)[0]) for x in MASKS)

    def base(s):
        u = copy(copy(s))
        assert settled(u)
        return (0, 15840, 35280, 59952)[u[0].bit_count()]

    def error(s):
        return 32*outcome(s, s[-1])[1]+fresh(s, base)-32*base(s)

    # The transient correction has denominator 32*L.
    def correction(s):
        return error(s)+error(copy(s))

    gains = []
    for s in PHYSICAL:
        c = copy(s)
        assert base(c) == base(s)
        if settled(s):
            assert error(s) == correction(s) == 0
        assert correction(s)-correction(c) == error(s)
        assert 0 <= 64*base(s)+correction(s) <= 64*max(A)
        gain = (sum(32*W[x]*outcome(s, x)[1] for x in MASKS)
                -32*32*outcome(s, s[-1])[1]+fresh(s, correction)-32*correction(c))
        gains.append(gain)
    initial = F(sum(W[x]*base((0, 1, x)) for x in MASKS), 32*L)
    assert sum(W[x]*correction((0, 1, x)) for x in MASKS) <= 0
    bound = F(max(gains), 32*32*L)
    assert (initial, bound) == (F(2056, 605), F(28427, 11616))
    return dict(rows=len(PHYSICAL), initial=str(initial), residual=str(bound))


def checks():
    assert len(STATES) == len(A) == len(Z) == 21
    assert A[0] == Z[0] == min(A+Z) == 0
    delta = F(EXTRA, L)
    assert delta == F(482, 1815)
    q = F(31, 32)
    assert 1+delta*(1-1/(2*q)) == F(4233, 3751)
    groups = Counter()
    margins = {}
    for s in STATES:
        row, counts = verify(s)
        margins[''.join(map(str, s))] = row
        groups.update(counts)
    assert all(groups[name] > 0 for name in ('merge', 'keep', 'ordinary'))
    return dict(status='pass', min_copy='1/2', states=len(STATES),
                premium=str(delta), potential_max=str(F(max(A+Z), L)),
                posterior_checks=dict(groups), margins=margins, upper=matching_upper())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print(json.dumps(checks(), sort_keys=True, indent=2))

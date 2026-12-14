"""Queue-only optimality with three slots per epoch and a paid setup slot.

The main check is finite and covers all positive epoch counts. The independent
history backup at the end is intended for small E. Only Python stdlib is used.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import permutations, product
import json
from math import comb, gcd, lcm


# Actions are *bits* in this first model. A mask bit means a live exit.
B = (1, 2, 4)
M = range(8)
W = (1, 5, 5, 5, 5, 5, 5, 1)
# Boundary classes are (number full, installed full). The third coordinate
# in a complete label holds the previous mask on the ordered empty lanes.
STATES = ((0, 0), (1, 0), (2, 0), (1, 1), (2, 1), (3, 1))
LABELS = tuple((c, f, z) for c, f in STATES for z in range(1 << (3-c)))


def rule(state):
    i, q, order = state
    if not i & q or q == 7:
        return i
    return next(j for j in order if not j & q)


def step(state, m, action):
    i, q, order = state
    loss = int(i != action or bool(q & action))
    tested = q if i != action else q | action
    # Stable promotion by the publicly known pre-service occupancy.
    order = tuple(sorted(order, key=lambda j: not j & tested))
    return loss, (action, tested & ~m, order)


def finish(state, m, slot=0, first=None):
    """One possible first deviation, followed by the rule to epoch end."""
    cost = 0
    for _ in range(slot, 3):
        loss, state = step(state, m, first if first else rule(state))
        cost += loss
        first = None
    return cost, label(state, m)


def label(state, m):
    i, q, order = state
    assert not q & m
    empty = [j for j in order if not j & q and j != i]
    if not i & q:
        empty.insert(0, i)
    z = sum(1 << k for k, j in enumerate(empty) if j & m)
    return q.bit_count(), int(bool(q & i)), z


def representative(c, f):
    return (4 if f else 1, (0, 4, 6, 7)[c], B)


EPOCH = {s: tuple(finish(representative(*s), m) for m in M) for s in STATES}


@cache
def recency(E):
    """Exact drop numerator in p^k (1-p)^(E-1-k), and denominator 32^E."""
    if E < 1:
        raise ValueError("E must be positive")
    tail = {a: (0,) for a in LABELS}
    for n in range(E):
        mass = [32**n * comb(n, k) for k in range(n+1)]

        def row(drop, dest):
            return tuple(d + drop * w for d, w in zip(tail[dest], mass))

        values = {s: [row(*entry) for entry in EPOCH[s]] for s in STATES}
        fresh = {s: tuple(sum(w * v for w, v in zip(W, col))
                          for col in zip(*values[s])) for s in STATES}
        if n == E-1:
            return fresh[0, 0], 32**E
        tail = {(c, f, z): tuple(x + 32*y for x, y in zip(
            (*fresh[c, f], 0), (0, *values[c, f][z]))) for c, f, z in LABELS}


def check_classes():
    """Verify both kernels for all raw boundary states, including priority."""
    assert len(LABELS) == 21 and sum(W) == 32
    checks = 0
    for i, q, order in product(B, M, permutations(B)):
        state = i, q, order
        s = q.bit_count(), int(bool(i & q))
        outcomes = [finish(state, m) for m in M]
        assert Counter(zip(W, outcomes)) == Counter(zip(W, EPOCH[s]))
        for m in M:
            if not m & q:
                c, f, z = label(state, m)
                assert outcomes[m] == EPOCH[c, f][z]
                checks += 1
    assert checks == 486
    return checks


# H_n is future loss under the rule given the *previous* mask.
# Subtract a common base for nonzero previous masks (installed live, q=0)
# and a different common base for zero (all full). The seven resulting
# values below suffice at destinations of a complete epoch of the rule.
def core(a, x, g, z, w, u):
    c, f, m = a
    if m == 0:
        return {(3, 1): 0, (2, 1): w, (2, 0): u}[c, f]
    if f:
        assert a == (2, 1, 1)
        return z
    assert m & 1
    return (0, x, x + g)[c]


def advance(x, g, z, w, u, p):
    """One exact step from the seven destination values to all 21 values."""
    def old(a):
        return core(a, x, g, z, w, u)

    fresh = {s: sum(weight * (loss + old(a))
                    for weight, (loss, a) in zip(W, EPOCH[s])) for s in STATES}
    y = x + g
    assert tuple(fresh.values()) == (
        16 + w + 10*x + 5*z, 16 + 20*x + 5*y, 17 + 15*x + 15*y,
        48 + u + 20*x + 5*y, 48 + 15*x + 15*y, 49 + 15*x + 15*y)
    out = {}
    for c, f, m in LABELS:
        d, a = EPOCH[c, f][m]
        assert bool(a[-1]) == bool(m)
        redraw = F(fresh[c, f] - fresh[(0, 0) if m else (3, 1)], 32)
        copied = d + old(a) - (0 if m else 3)
        out[c, f, m] = (1-p)*redraw + p*copied
    return out


BOX = tuple(product((F(-1, 4), F(0)), (F(-1, 64), F(1, 16))))
FLAGS = tuple(product((0, 1), repeat=3))


def check_dynamics():
    # The recurrence identities are affine in x, g and at most quadratic
    # in p. The box test for each redraw bracket uses only affine terms.
    for x, g in ((F(0), F(0)), *BOX):
        for p in (0, F(1, 2), 1):
            r = 1-p
            first = advance(0, 0, 0, 0, 0, p)
            new = advance(x, g, x+g+F(31+p, 32), -F(1+31*p, 32), -1, p)
            for table in (first, new):
                a = table[1, 0, 1]
                b = table[2, 0, 1] - a
                assert F(-1, 4) <= a <= 0 and F(-1, 64) <= b <= F(1, 16)
                for label_ in {dest for row in EPOCH.values() for _, dest in row}:
                    assert table[label_] == core(
                        label_, a, b, a+b+F(31+p, 32), -F(1+31*p, 32), -1)
            assert first[1, 0, 1] == 0 and first[2, 0, 1] == F(r, 32)
            redraw_x = 10*x/32 - F(77-13*p, 512)
            redraw_g = (10*g + 1 + 5*x)/32
            assert F(-1, 4) <= redraw_x <= 0 and F(-1, 64) <= redraw_g <= F(1, 16)
            assert new[1, 0, 1] == p*x + r*redraw_x
            assert new[2, 0, 1] - new[1, 0, 1] == p*g + r*redraw_g


def deviations():
    """All alternatives after relabelling priority as ABC.

    Each prefix consists of empty lanes known live since the last redraw.
    At slot zero this information concerns the previous mask.
    """
    for i, q, slot in product(B, M, range(3)):
        state = i, q, B
        for j in B:
            if j == rule(state):
                continue
            costs = []
            for m in M:
                d, a = finish(state, m, slot, j)
                e, b = finish(state, m, slot)
                costs.append((d-e, a, b))
            empty = [b for b in B if not b & q]
            for length in range(len(empty)+1):
                good = sum(empty[:length])
                masks = tuple(m for m in M if not m & q and m & good == good)
                assert masks
                yield (i, q, slot, j, length), (costs, masks)


def check_deviations():
    tests = dict(deviations())
    assert len(tests) == 360
    exceptional = Counter()
    # n = 0, 1, or any n >= 2 complete epochs AFTER the current one.
    # Activate each occurrence of p separately, then group by total degree.
    for n in range(3):
        for x, g in (BOX if n == 2 else [(0, 0)]):
            rows = {key: [0]*4 for key in tests}
            for prev, p, t in FLAGS:
                if not n:
                    tail = dict.fromkeys(LABELS, 0)
                elif n == 1:
                    tail = advance(0, 0, 0, 0, 0, p)
                else:
                    tail = advance(x, g, x+g+F(31+prev, 32),
                                   -F(1+31*prev, 32), -1, p)
                k = prev+p+t
                for key, (costs, masks) in tests.items():
                    d = [loss + tail[a] - tail[b] for loss, a, b in costs]
                    if key[2] == 0 and not t:
                        amount = sum(W[m] for m in masks)
                        value = F(amount * sum(w*v for w, v in zip(W, d)), 32)
                    else:
                        value = sum(W[m]*d[m] for m in masks)
                    rows[key][k] += value
            for (i, q, slot, j, length), row in rows.items():
                if n == 1 and slot == 0 and q.bit_count() == 2 and q & i:
                    assert q & j
                    c = 60 - 10*length
                    # Degree-three elevation of (5120 p - c (1-p)^2) / 1024.
                    assert [1024*v for v in row] == [-c, 5120-c, 10240, 5120]
                    exceptional[c] += 1
                else:
                    assert min(row) >= 0, (n, x, g, i, q, slot, j, length, row)
    assert exceptional == {50: 12, 60: 12}
    return dict(states=len(LABELS), tests=len(tests), rows=6*len(tests),
                exceptional=dict(exceptional), threshold_polynomial=[-3, 262, -3])


# Independent finite-horizon backup. Lane numbers here are indices 0, 1, 2.
# Relabelling the installed lane as 0 preserves each objective and every
# possible future observation. Keep both orders for the two remaining lanes.
def relabelings(installed):
    for order in permutations(range(3)):
        if order[0] == installed:
            perm = tuple(sum(((m >> j) & 1) << k for k, j in enumerate(order))
                         for m in M)
            yield perm, tuple(perm.index(m) for m in M)


PERMS = tuple(tuple(relabelings(i)) for i in range(3))


def interval(E, lo, hi):
    if E < 1 or not 0 <= lo <= hi <= 1:
        raise ValueError("Use E >= 1 and rational 0 <= lo <= hi <= 1")
    d = lcm(lo.denominator, hi.denominator)
    return d, int(lo*d), int(hi*d)


@cache
def bounds(E, lo=0, hi=1, *, objective="drops", conflict=None):
    """Full history optimum per coefficient, midpoint policy row, denominator.

    The variable is t with p = (1-t)*lo + t*hi. Numerators multiply
    t^k (1-t)^(E-1-k). Intended for small E. The optional conflict flag
    partitions deterministic policies at E=3 as described in the note.
    """
    d, left, right = interval(E, lo, hi)
    if objective not in ("drops", "ratio_floor"):
        raise ValueError("Unknown objective")
    if conflict is not None and (E != 3 or conflict not in ("full", "empty")):
        raise ValueError("The conflict split is only for E=3")
    zero = (0,) * E
    pad = [[comb(n, k)*(32*d)**n for k in range(n+1)] for n in range(E)]

    def move(t, installed, q, prior):
        if t == 3*E:
            return zero, zero
        if t and t % 3 == 0:
            total = tuple(map(sum, zip(*prior)))

            def predict(row, w):
                a = [32*left*x + (d-left)*w*y for x, y in zip(row, total)]
                b = [32*right*x + (d-right)*w*y for x, y in zip(row, total)]
                return tuple(u+v for u, v in zip((*a, 0), (0, *b)))

            prior = tuple(predict(row, w) for row, w in zip(prior, W))
        scale = gcd(*(x for row in prior for x in row))
        assert scale > 0
        if scale > 1:
            prior = tuple(tuple(x//scale for x in row) for row in prior)
        q, prior = min((f[q], tuple(prior[m] for m in inv))
                       for f, inv in PERMS[installed])
        result = dp(t, q, prior)
        return tuple(tuple(x*scale for x in row) for row in result)

    @cache
    def dp(t, q, prior):
        epoch = t//3
        empty = (0,)*(epoch+1)

        def branch(i):
            active = q if i else q | 1
            dropped = int(bool(i or q & 1))
            groups = {}
            for m, row in enumerate(prior):
                if any(row):
                    groups.setdefault(active & ~m, [empty]*8)[m] = row
            low, high = [0]*E, [0]*E
            for obs, weights in groups.items():
                cost = dropped
                if objective == "ratio_floor":
                    # 2T - 5Y = 2(rejections + failed exits) - admissions.
                    cost = 2*(obs.bit_count() + int(not i and q & 1)) + dropped - 1
                if cost:
                    for a, x in enumerate(map(sum, zip(*weights))):
                        for b, y in enumerate(pad[E-1-epoch]):
                            low[a+b] += cost*x*y
                            high[a+b] += cost*x*y
                child = move(t+1, i, obs, tuple(weights))
                for j, (x, y) in enumerate(zip(*child)):
                    low[j] += x
                    high[j] += y
            return tuple(low), tuple(high)

        actions = range(3)
        if conflict and t == 3 and q & 1 and q.bit_count() == 2:
            actions = [i for i in actions if bool(q & (1 << i)) == (conflict == "full")]
        branches = list(map(branch, actions))
        return (tuple(map(min, zip(*(a for a, _ in branches)))),
                min((b for _, b in branches), key=sum))

    low, high = move(0, 0, 0, tuple((w,) for w in W))
    dp.cache_clear()
    assert all(x <= y for x, y in zip(low, high))
    return low, high, 32*(32*d)**(E-1)


def enumerate_rule(E, lo=0, hi=1, *, remember=False, repair=False):
    """Small-horizon control using packet IDs and one trace at a time."""
    d, left, right = interval(E, lo, hi)
    total = [0]*E
    for masks in product(M, repeat=E):
        weights = (W[masks[0]],)
        for old, new in zip(masks, masks[1:]):
            a, b = (32*v*(old == new) + (d-v)*W[new] for v in (left, right))
            weights = tuple(a*x+b*y for x, y in zip((*weights, 0), (0, *weights)))
        pending, lost, delivered = {}, set(), set()
        route = 0
        tests = [0]*3
        for t in range(3*E):
            action = min(range(3), key=lambda j: (j in pending, j != route, -tests[j]))
            if repair and t == 3*(E-2) and route in pending and len(pending) == 2:
                action = route
            if action != route or action in pending:
                lost.add(t)
            else:
                pending[action] = t
            route = action
            for j in tuple(pending):
                if remember:
                    # Most recent differing test wins. Simultaneous tests
                    # preserve the previous order, including earlier ties.
                    tests[j] |= 1 << t
                if masks[t//3] & (1 << j):
                    delivered.add(pending.pop(j))
        delivered.update(pending.values())
        assert not delivered & lost and delivered | lost == set(range(3*E))
        for k, w in enumerate(weights):
            total[k] += w*len(lost)
    return tuple(total), 32*(32*d)**(E-1)


def greedy(E, lo=0, hi=1):
    return enumerate_rule(E, lo, hi)


def small_checks():
    out = {}
    for e in range(1, 5):
        low, feasible, den = bounds(e)
        row, mass = recency(e)
        assert (row, mass) == enumerate_rule(e, remember=True) == (feasible, den)
        fixed, _ = greedy(e)
        if e <= 3:
            assert fixed == row
        else:
            assert tuple(x-y for x, y in zip(fixed, row)) == (9600, 9600, 0, 0)
        assert bounds(e, objective="ratio_floor")[:2] == ((0,)*e, (0,)*e)
        out[e] = dict(coefficient_minima=low, recency=row, alphabetic=fixed,
                      denominator=mass)
    assert out[2]["recency"] == (1216, 736)
    assert out[3]["coefficient_minima"] == (58976, 85184, 26624)
    assert out[4]["coefficient_minima"] == (2503500, 5963648, 4403200, 950272)
    for action in ("empty", "full"):
        high = F(1, 64)
        low, feasible, den = bounds(3, 0, high, conflict=action)
        assert low == feasible
        assert (low, den) == enumerate_rule(3, 0, high, remember=True,
                                            repair=(action == "full"))
        out[3][action + "_optimum_on_0_to_1_over_64"] = (low, den)
    assert enumerate_rule(3, remember=True, repair=True)[0] == (58976, 90304, 31744)
    return out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O, assertions are the checks.")
    raw = check_classes()
    check_dynamics()
    print(json.dumps(dict(raw_boundary_checks=raw, all_horizons=check_deviations(),
                          small=small_checks()), indent=2, sort_keys=True))

"""Held rare-redraw certificate for ages (1, 2, 3), using only integers and rationals."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json

A, B, C = LANES = (1, 2, 4)
MASKS, W = range(8), (1, 5, 5, 5, 5, 5, 5, 1)
DEAD = (0, 7, C)
STATES = (DEAD,) + tuple((z, q, i) for z, q, i in product(MASKS, MASKS, LANES)
                          if z & i and not z & q)
INDEX = {s: k for k, s in enumerate(STATES)}
WORDS = tuple(product(LANES, repeat=3))
BIAS = {(B, C): -11, (C, C): -6}

# Coefficients in 32 R(c), in order of increasing eigenvalue.
LINEAR = F(184469, 2992)
TERMS = ((5, F(55, 27)), (10, -F(570, 121)), (15, -F(345, 289)))


def first(mask):
    return mask & -mask


def command(k, prefix, i):
    """Run after detection. The first k bits are now known."""
    assert 1 <= k <= 3 and 0 <= prefix < 2**k
    if prefix:
        return i if prefix & i else first(prefix)
    if k == 3:
        return A  # First of A, B, C on a fully known dead mask.
    return i if i >= 2**k else 2**k


def epoch(y, q, i, j):
    loss = 0
    for _ in range(3):
        if i != j or q & j:
            loss += 1
        else:
            q |= j
        q &= ~y
        i = j
    return loss - 3 * (y == 0), q, i


def event(s, word, y, plan=None):
    """Return centered cost and settled state. k counts holds since redraw."""
    z, q, i = s
    loss = 0
    m = first(z ^ y).bit_length() if z != y else 4
    for k in range(3):
        if k < m:
            j = word[k]
        elif plan is None:
            j = command(k, y % (2**k), i)
        else:
            # m=1 gives (first choice, second if B=0, second if B=1).
            # m=2 has just one choice. No plan sees C early.
            j = plan[0] if k == m else plan[1 + int(bool(y & B))]
        d, q, i = epoch(y, q, i, j)
        loss += d
    if y == 0:
        return loss + q.bit_count() - 3, DEAD
    j = command(3, y, i)
    return loss + int(j != i), (y, q, j)


def row(s, word):
    cost = 0
    counts = [0] * len(STATES)
    for y in MASKS:
        loss, dest = event(s, word, y)
        cost += W[y] * loss
        counts[INDEX[dest]] += W[y]
        if y == s[0]:
            assert loss == 0 and dest == s
    return cost, tuple(counts)


def model():
    """Frozen charge, initial row, event charges and transition rows in 1/32 units."""
    initial = [0] * len(STATES)
    frozen = 0
    for z in MASKS:
        s = (z, 0, first(z)) if z else DEAD
        frozen += W[z] * (int(not z & A) if z else -3)
        initial[INDEX[s]] += W[z]
    g, p = zip(*(row(s, (s[-1],) * 3) for s in STATES))
    return frozen, tuple(initial), g, p


def commands(i, reports):
    """Only the installed lane and the dated report stream enter this policy."""
    empty_run = 0
    for t, (complete, ab, a) in enumerate(reports):
        if t == 0:
            start = complete
        estimate = start if t < 3 else complete
        empty_run = 0 if estimate else empty_run + 1
        if t >= 1 and (a ^ ab) & A:
            i = command(1, a, i)
        elif t >= 2 and (ab ^ complete) & (A | B):
            i = command(2, ab, i)
        elif estimate:
            i = command(3, estimate, i)
        else:
            i = LANES[min(3, empty_run)-1]
        yield i


def check_blocks():
    """Exercise the causal rule separately from the known-redraw calculation."""
    checked = 0
    for z, q, i in product(MASKS, MASKS, LANES):
        if z & q:
            continue
        s = (z, q, i if z & i else first(z)) if z else DEAD
        setup = int(not z & i) if z else q.bit_count() - 3
        for k, y in product(range(3, 7), MASKS):
            # At t the controller sees the full mask at t-3, AB at t-2,
            # A at t-1 and no bits of the current mask.
            days = [z] * (k+3) + [y] * 6
            reports = ((days[t], days[t+1] & 3, days[t+2] & 1)
                       for t in range(len(days)-3))
            loss, full, old = 0, q, i
            for mask, j in zip(days[3:], commands(i, reports)):
                d, full, old = epoch(mask, full, old, j)
                loss += d
            price, dest = event(s, (s[-1],) * 3, y)
            assert (loss, (y, full, old)) == (setup + price, dest)
            checked += 1
    assert checked == 2592
    return checked


def check_trees():
    """Enumerate decisions on each nontrivial branch of a first changed report."""
    counts = Counter()
    margins = []
    for s in STATES:
        for word in (WORDS if s == DEAD else [(s[-1],) * 3]):
            for m in (1, 2):
                masks = [y for y in MASKS if first(s[0] ^ y) == 2**(m-1)]
                assert len(masks) == 2**(3-m)
                chosen = [event(s, word, y) for y in masks]
                for plan in product(LANES, repeat=3 if m == 1 else 1):
                    extra = 0
                    changed = []
                    for y, (loss, dest) in zip(masks, chosen):
                        alt, other = event(s, word, y, plan)
                        extra += W[y] * (alt - loss)
                        if dest != other:
                            changed.append((W[y], dest, other))
                    margin = 32 * extra - 15 * sum(w for w, _, _ in changed)
                    if margin > 0:
                        counts["positive"] += 1
                        margins.append(margin)
                        continue
                    assert extra == 0
                    if not changed:
                        counts["same"] += 1
                    elif all(i == j and q != u and q & u == q
                             for _, (_, q, i), (_, u, j) in changed):
                        counts["more_full"] += 1
                    else:
                        assert all(q == u and i == A and j == B
                                   for _, (_, q, i), (_, u, j) in changed)
                        counts["slower"] += 1
    assert counts == dict(positive=1506, same=108, more_full=4, slower=2)
    assert min(margins) == 10
    return dict(counts), min(margins)


def check_words():
    target, distribution = row(DEAD, (C,) * 3)
    assert target == 102
    prices, equal = [], []
    for word in WORDS:
        price, other = row(DEAD, word)
        assert other == distribution
        prices.append(price)
        slack = price - target + BIAS.get(word[:2], 0) - BIAS.get(word[1:], 0)
        assert slack >= 4 * int(word[2] != C)
        if not slack:
            equal.append(word)
    # Equality in the version without the final-lane penalty.
    assert equal == [(A, B, C), (A, C, C), (C, C, C)]
    return prices


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def times(a, p):
    return tuple(dot(a, col) for col in zip(*p))


def check_formula(initial, g, p):
    coeff = [(32, LINEAR)] + [(k, F(32-k, 32)*u) for k, u in TERMS]
    h = b = initial
    moments = []
    for k, (root, _) in enumerate(coeff):
        moment = F(dot(h, g), 32)
        assert moment == sum(u*x**k for x, u in coeff)
        moments.append(str(moment))
        h = times(h, p)
        b = tuple(x - root*y for x, y in zip(times(b, p), b))
    # b = initial * product(P - root I). Its subsequent moments are zero.
    assert times(b, p) == tuple(5*x for x in b) and dot(b, g) == 0
    assert b == (0, 33750, -33750, -33750, 33750) + (0,) * 23
    return moments


def limit(c, n=18):
    """Enclose 32 R(c) using consecutive alternating sums for each exponential."""
    c = F(c)
    if not 0 <= c <= F(1, 4) or not isinstance(n, int) or n < 0:
        raise ValueError("Use 0 <= c <= 1/4 and a nonnegative integer order")
    lo = hi = 12 + LINEAR*c
    for k, u in TERMS:
        x = (32-k)*c/32
        term = F(1)
        total = F(0)
        for j in range(1, n+1):
            term *= -x/j
            total -= term
        after = total + term*x/(n+1)
        lo += min(u*total, u*after)
        hi += max(u*total, u*after)
    return lo, hi


def checks():
    frozen, initial, g, p = model()
    assert frozen == 12 and len(STATES) == 28
    assert sum(initial) == 32 and all(sum(r) == 32 for r in p)
    assert min(g) == 52 and max(g) == 112
    preferred = [g[INDEX[z, q, i]]-g[INDEX[z, q, first(z)]]
                 for z, q, i in STATES if z and i != first(z)]
    assert min(preferred) == 15
    blocks = check_blocks()
    words = check_words()
    counts, margin = check_trees()
    moments = check_formula(initial, g, p)
    samples = {}
    for k in range(17):
        c = F(k, 64)
        lo, hi = limit(c)
        u, v = limit(c, 23)
        assert lo <= u <= v <= hi and hi-lo < F(1, 10**15)
        if k in (0, 8, 16):
            samples[str(c)] = [str(lo), str(hi)]
    return dict(status="pass", ages=[1, 2, 3], states=len(STATES),
                event_numerators=g, first_live_advantages=preferred,
                plan_counts=counts, minimum_margin_times_32=margin,
                dead_prices_lexicographic=words, causal_blocks=blocks,
                derivative_moments=moments,
                units="32 R_E - 3 E", samples=samples)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(json.dumps(checks(), indent=2, sort_keys=True))

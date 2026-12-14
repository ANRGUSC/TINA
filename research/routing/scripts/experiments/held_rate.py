"""Exact checks of the held delivery-floor limit. No external solver."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json

W = (1, 5, 5, 5, 5, 5, 5, 1)
MASKS = range(8)
LANES = (1, 2, 4)
STATES = ((0, 0), (1, 0), (2, 0), (1, 1), (2, 1), (3, 1))


def charge(k, d):
    return 3*k + d*(2 + int(k == 1))


@cache
def replay(q, old, i, x):
    """Return final queues, admissions and the two overhead charges."""
    start = q
    y = j = f = deliveries = attempts = 0
    for _ in range(3):
        if old == i:
            attempts += 1
            if q & i:
                j += 1
            else:
                q |= i
                y += 1
        old = i
        attempts += q.bit_count()
        deliveries += (q & x).bit_count()
        q &= ~x
        f += q.bit_count()
    change = q.bit_count() - start.bit_count()
    assert deliveries + change == y and attempts + change == 2*y + j + f
    assert q == (start | i) & ~x
    return q, y, j, f


def local_checks():
    checks = Counter()
    for q, old, i, x in product(MASKS, LANES, LANES, MASKS):
        u, y, j, f = replay(q, old, i, x)
        k, d = u.bit_count(), int(x == 0)
        added = int(not (i & q) and not (i & x))
        for fresh in (1, 0):
            if not fresh and (q & x or bool(old & q) == bool(old & x)):
                continue
            n = int(bool(i & q) and (fresh or not d))
            assert j + f + 2*added + 3*fresh >= charge(k, d) + 2*n
            assert y + 3*n <= 3*(1-d) + added + 3*fresh
            assert added <= k
            if not fresh:
                assert q.bit_count() + added == k
            checks['fresh' if fresh else 'copy'] += 1
    for q, i in product(MASKS, LANES):
        b = (q | i).bit_count()
        real, canon = Counter(), Counter()
        for x, w in enumerate(W):
            real[replay(q, 1, i, x)[0].bit_count(), int(x == 0)] += w
            canon[thin(b, x), int(x == 0)] += w
        assert real == canon
        checks['relabel'] += 1
    for k, l in product(range(4), repeat=2):
        assert sum(w*max(0, thin(k, x) - thin(l, x))
                   for x, w in enumerate(W)) == 16*max(0, k-l)
        assert sum(w*max(0, thin(k, x) - thin(l, x))
                   for x, w in enumerate(W) if x) == 15*max(0, k-l)
        checks['shrink'] += 1
    return checks


def deviation_checks():
    """One extra fill on a dead extension, and repayment along any shared suffix."""
    checks = Counter()
    for q, old, i, j in product(MASKS, LANES, LANES, LANES):
        if not (old & q and i & q) or j & q:
            continue
        u, y, _, _ = replay(q, old, i, 0)
        v, z, _, _ = replay(q, old, j, 0)
        assert u == q and v == q | j and z == y+1
        for action, x in product(LANES, MASKS):
            if action & q:
                a, ya, _, _ = replay(u, i, action, x)
                b, yb, _, _ = replay(v, j, action, x)
                assert ya == yb and b == a | (j & ~x)
                checks['deviation'] += 1
    for q, v, old, i, x in product(MASKS, MASKS, LANES, LANES, MASKS):
        if q & ~v:
            continue
        a, ya, _, _ = replay(q, old, i, x)
        b, yb, _, _ = replay(v, old, i, x)
        assert not (a & ~b)
        assert ya + (b ^ a).bit_count() <= yb + (q ^ v).bit_count()
        checks['suffix'] += 1
    return checks


def reset_checks():
    """An all-live redraw wipes any mismatch, regardless of pending commands."""
    checked = 0
    for q, old, i, fresh_old, x in product(MASKS, LANES, LANES, LANES, MASKS):
        u, _, _, _ = replay(q, old, i, 7)
        assert not u and all(thin(b, 7) == 0 for b in (1, 2, 3))
        # After enough all-live copies, the last installed lane can be arbitrary.
        a = choose(7, u, fresh_old)
        v, _, _, _ = replay(u, fresh_old, a, x)
        assert v == fresh_old & ~x
        assert choose(7, u, a) == a and replay(v, a, a, x)[0] == v
        settled = choose(x, v, a)
        assert replay(v, a, settled, x)[0] == v
        checked += 1
    return checked


def thin(b, x):
    return ((2**b - 1) & ~x).bit_count()


def redraw(b):
    counts = Counter()
    for x, w in enumerate(W):
        counts[thin(b, x), int(x == 0)] += w
    assert counts.keys() <= set(STATES)
    return counts


def rows():
    ans = []
    for b in (1, 2, 3):
        row = Counter()
        for (k, d), w in redraw(b).items():
            row[k+1-d] += w
        ans.append([row[i] for i in (1, 2, 3)])
    assert ans == [[17, 15, 0], [6, 21, 5], [1, 15, 16]]
    return ans


def single_dead(a, b, h):
    """32 times probability of a single occupied lane and a dead mask."""
    return Q(101, 416) + Q(15, 16)*a + Q(20, 13)*b - Q(55, 32)*h


def finite(E, r):
    """Compare the six-state recursion with all four closed-form modes."""
    g, f, p = 1-r/2, 1-13*r/16, 1-r
    law = {(0, 0): Q(31, 32), (1, 1): Q(1, 32)}
    G = 0
    for s in range(E):
        assert sum(law.values()) == 1
        assert 32*sum(v*k for (k, d), v in law.items()) == 31-30*g**s
        assert 32*law.get((1, 1), 0) == single_dead(g**s, f**s, p**s)
        assert 32*sum(v*d for (k, d), v in law.items()) == 1
        G += sum(v*charge(k, d) for (k, d), v in law.items())
        nxt = Counter()
        for (k, d), v in law.items():
            nxt[k, d] += p*v
            for kd, w in redraw(k+1-d).items():
                nxt[kd] += r*v*w/32
        law = nxt

    def avg(x):
        return (1-x**E)/(E*(1-x)) if x != 1 else Q(1)

    lam = G / Q(93*E, 32)
    z = single_dead(avg(g), avg(f), avg(p))
    assert lam == (95-90*avg(g)+z)/93
    assert 2 <= 31*lam <= 32 and 50 <= 93*lam + 45*g**(E-1)
    return lam


def full_chain(E, r):
    """With full dead queues the expected count has only one decaying mode."""
    law = {(0, 0): Q(31, 32), (3, 1): Q(1, 32)}
    for t in range(E):
        assert sum(law.values()) == 1
        v = (1-17*r/32)**t
        assert 32*sum(k*z for (k, d), z in law.items()) == 33-30*v
        assert 32*sum(charge(k, d)*z for (k, d), z in law.items()) == 101-90*v
        nxt = Counter()
        for (k, d), val in law.items():
            nxt[k, d] += (1-r)*val
            for (l, e), w in redraw(k+1-d).items():
                nxt[3 if e else l, e] += r*val*w/32
        law = nxt


def check_support(E, r, lam):
    """Grant the very first mask and all previous masks and minimize the margin."""
    tau = lam-Q(2, 31)
    kernel = [[(1-r)*int(z == x) + r*Q(W[x], 32) for x in MASKS] for z in MASKS]

    @cache
    def visit(n, q, old, z):
        if not n:
            return 0
        best = []
        for i in LANES:
            value = -Q(13, 31)*int(bool(z and (q & i)))
            for x, w in enumerate(kernel[z]):
                if w:
                    u, y, j, f = replay(q, old, i, x)
                    value += w*(j + f - tau*y + visit(n-1, u, i, x))
            best.append(value)
        return min(best)

    def first(i, x):
        u, y, j, f = replay(0, 1, i, x)
        return j + f - tau*y + visit(E-1, u, i, x)

    lhs = sum(Q(w, 32)*min(first(i, x) for i in LANES) for x, w in enumerate(W))
    rhs = Q(2, 31)*Q(93*E, 32) - (9+6*tau)*(1+(E-1)*r)
    assert lhs >= rhs
    return lhs-rhs


def choose(mask, dated_q, old):
    if mask:
        return old if old & mask else mask & -mask
    if not dated_q:
        return 1
    pool = (dated_q & ~old) or dated_q
    return pool & -pool


def isolated(age):
    """Inputs to choose come only from dated reports and the command tape."""
    dates = (1, 1+age, 1+2*age)
    E = dates[-1]+age+3
    paths = switches = 0
    for masks in product(MASKS, repeat=4):
        full = [masks[sum(s <= t for s in dates)] for t in range(E)]
        q = dated_q = 0
        old = 1
        tape = []
        for t, m in enumerate(full):
            s = t-age
            report = masks[0] if s < 0 else full[s]
            if s >= 0:
                dated_q = (dated_q | tape[s]) & ~report
            i = choose(report, dated_q, old)
            tape.append(i)
            if t in dates:
                assert (q | i).bit_count() == q.bit_count()+int(full[t-1] != 0)
            u, y, j, f = replay(q, old, i, m)
            if not t:
                assert u.bit_count() == int(not m)
            elif t not in dates:
                assert u == q
            if t and all(t < v or t > v+age for v in dates):
                assert y == 3*int(bool(m)) and j+f == charge(u.bit_count(), int(not m))
                if not m and u.bit_count() >= 2:
                    assert i != old and j == 2
                    switches += 1
            old, q = i, u
        paths += 1
    assert switches
    return paths, switches


def mean_bounds(x):
    """Alternating Taylor bounds for the integral of exp(-x*t), t in [0,1]."""
    assert 0 <= x <= 1
    total = term = Q(1)
    for n in range(1, 26):
        term *= -x/(n+1)
        total += term
    return total, total-term


def decimal_bounds(lo, hi, digits=12):
    s = 10**digits
    a, b = lo*s//1, -((-hi*s)//1)
    assert 0 <= b-a <= 1
    return [f'{x//s}.{x%s:0{digits}d}' for x in (a, b)]


def limit(c):
    (a, A), (b, B), (p, P) = [mean_bounds(x) for x in (c/2, 13*c/16, c)]
    lo = 2+(95-90*A+single_dead(A, b, P))/93
    hi = 2+(95-90*a+single_dead(a, B, p))/93
    if not c:
        assert lo == hi == Q(64, 31)
    bonus = Q(5, 93)*mean_bounds(31*c/32)[0] if c else Q(0)
    full = 2+(101-90*mean_bounds(17*c/32)[1])/93 if c else lo
    if c:
        assert full >= hi + Q(5, 93)
    return dict(pooled=decimal_bounds(lo, hi),
                dead_prefix_lower=decimal_bounds(lo+bonus, lo+bonus)[0],
                delivery_maximizer_lower=decimal_bounds(full, full)[0])


def main():
    checks = local_checks()
    checks.update(deviation_checks())
    checks['reset'] = reset_checks()
    cases = 0
    for e in (1, 2, 5, 12):
        for r in (Q(0), Q(1, 8*e), Q(1, e), Q(1)):
            full_chain(e, r)
            lam = finite(e, r)
            check_support(e, r, lam)
            cases += 1
    checks['oracle_support'] = cases
    checks['isolated_paths_and_settled_dead_switches'] = {
        str(age): isolated(age) for age in (1, 2, 3, 7)}
    many = dict(pooled=2+(95+Q(101, 416))/93, delivery_maximizer_lower=2+Q(101, 93))
    assert many['pooled'] == Q(38999, 12896)
    print(json.dumps(dict(redraw_rows=rows(), checks=checks, many_redraws=many,
                          limits={str(c): limit(c) for c in (Q(0), Q(1, 8), Q(1))}),
                     indent=2, sort_keys=True, default=str))


if __name__ == '__main__':
    main()

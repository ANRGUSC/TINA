"""Exact propagation transforms, timer checks and a two-node count-up.

Python 3.10+. All arithmetic uses rational probabilities. Run next to tree_kernel.py.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json
from math import comb, prod

from tree_kernel import Timer, choose_tree

HALF = Q(1, 2)
P = Q(1, 4), Q(3, 4)


def solve(a, b, rhs):
    """Solve (Id - [a b])v = rhs by columns."""
    x, y = rhs
    det = (1-a[0])*(1-b[1])-a[1]*b[0]
    assert det > 0
    return (((1-b[1])*x+b[0]*y)/det, (a[1]*x+(1-a[0])*y)/det)


def line(k, lo, hi, d, z, reset, jitter=True, r=HALF, q=P, high=HALF):
    """Return E[z^T], E[T]. Without a reset all clocks start at fixed hi.
    With a reset, start at lo on first receipt and double on expiry.
    q already includes any independent suppression.
    """
    def stationary(v):
        return (1-high)*v[0]+high*v[1]

    def advance(t, v):
        mean = stationary(v)
        return tuple(mean+(1-r)**t*(x-mean) for x in v)

    def interval(i, phase, later):
        # 'next_hop' contains transforms averaged over the next link's state.
        # 'later' retains this link's two states at the next interval boundary.
        offsets = range(i//2, i) if jitter else [i-1]
        gap = i-phase
        success, mean = [0, 0], [0, 0]
        columns = [[0, 0], [0, 0]]
        for u in offsets:
            t = max(0, u-phase)
            p = q if u >= phase else (0, 0)
            g, m = next_hop[0 if reset else (u+d) % hi]
            for x, h in enumerate(advance(t, p)):
                success[x] += h*z**(t+d)*g
                mean[x] += h*(t+d+m)+(1-h)*gap
            for j, basis in enumerate(((1, 0), (0, 1))):
                v = advance(gap-t, basis)
                fail = advance(t, tuple((1-a)*b for a, b in zip(p, v)))
                for x in (0, 1):
                    columns[j][x] += fail[x]
        w = Q(1, len(offsets))

        def combine(reward, discount, field):
            rhs = [w*x for x in reward]
            a, b = [[w*discount*x for x in col] for col in columns]
            if later is None:
                return solve(a, b, rhs)
            v = later[field]
            return tuple(rhs[x]+a[x]*v[0]+b[x]*v[1] for x in (0, 1))

        return combine(success, z**gap, 0), combine(mean, 1, 1)

    stages = [lo] if reset else [hi]
    while stages[-1] < hi:
        stages.append(min(hi, 2*stages[-1]))
    next_hop = [(1, 0)]*(1 if reset else hi)
    for _ in range(k):
        later = None
        for i in reversed(stages):
            later = interval(i, 0, later)
        if reset:
            values = [later]
        else:
            values = [later]+[interval(hi, a, later) for a in range(1, hi)]
        next_hop = [(stationary(g), stationary(m)) for g, m in values]
    return next_hop[0]


def calendars(start, n, reset, jitter):
    """All due-frame lists through n-1, using the actual Timer and equal weights."""
    lo = 2 if reset else 4
    first = start if reset else 0
    lengths, t, i = [], first, lo
    while t < n:
        lengths.append(i)
        t, i = t+i, 4
    choices = [range(i//2, i) if jitter else [i-1] for i in lengths]
    for offsets in product(*choices):
        class Tape:
            def __init__(self):
                self.offsets = iter(offsets)

            def randrange(self, low, high):
                u = next(self.offsets)
                assert low == high//2 and low <= u < high
                return u

        clock = Timer(lo, 4, 19, jitter)
        clock.rng = Tape()
        clock.reset(first)
        due = [t for t in range(first, n) if clock.due(t) and t >= start]
        assert due == [a for j, u in enumerate(offsets)
                       if start <= (a := first+sum(lengths[:j])+u) < n]
        yield due, Q(1, prod(map(len, choices)))


def finite(k, n, d, reset, jitter, q):
    """Independent check by forward probability filtering, r=1/2, fair redraw."""
    dist = Counter({0: 1})
    for _ in range(k):
        out = Counter()
        for a, mass in dist.items():
            if a+d > n:
                continue
            for due, w in calendars(a, n, reset, jitter):
                low = high = w*mass/2
                for t in range(a, n-d+1):
                    if t in due:
                        out[t+d] += low*q[0]+high*q[1]
                        low, high = low*(1-q[0]), high*(1-q[1])
                    low, high = (3*low+high)/4, (low+3*high)/4
        dist = out
    return dist


def check_line():
    z, n, k = Q(7, 8), 16, 2
    checks = 0
    for reset, jitter, d, q in product((False, True), (False, True), (1, 2),
                                      ((1, 1), P, (Q(3, 16), Q(9, 16)))):
        law = finite(k, n, d, reset, jitter, q)
        mass = 1-sum(law.values())
        g, m = line(k, 2, 4, d, z, reset, jitter, q=q)
        g0 = sum(z**t*v for t, v in law.items())
        m0 = sum(t*v for t, v in law.items())+mass*n
        assert 0 <= mass < 1
        assert g0 <= g <= g0+mass*z**(n+1)
        assert m0 <= m <= m0+mass*k*(d+4+4*Q(1, min(q)))
        eps = (min(q)+Q(sum(q), 2))/2
        base = k*(d+3+int(jitter and not reset))
        for b in range((n-base)//4+1):
            tail = 1-sum(v for t, v in law.items() if t <= base+4*b)
            bound = sum(comb(k+b, i)*eps**i*(1-eps)**(k+b-i) for i in range(k))
            assert tail <= bound
        checks += 1
    for p in (HALF, Q(3, 4), Q(1)):
        g, m = line(3, 4, 16, 1, z, False, False, q=(p, p))
        assert m == 48/p and g == (p*z**16/(1-(1-p)*z**16))**3
        g, m = line(3, 4, 16, 1, z, True, True, q=(p, p))
        f = 1-p
        u = lambda i: sum(z**t for t in range(i//2, i))/(i//2)
        assert g == (p*z*(u(4)+f*z**4*u(8)+f*f*z**12*u(16)/(1-f*z**16)))**3
        assert m == 3*(1+Q(5, 2)+7*f+f*f*(14+16*f/p))
    # A trigger at the very frame of a pending emission can postpone it.
    timer = Timer(2, 4, 15, False)
    assert [i for i in range(5) if timer.due(i)] == [1]
    timer.reset(5)
    assert [i for i in range(5, 8) if timer.due(i)] == [6]
    for t in range(8, 40):
        timer.reset(t)
        assert not timer.due(t)
    assert [choose_tree([c, 55], 0, 15) for c in (40, 70, 71)] == [0, 0, 1]
    rows = {}
    for name, reset, jitter in (("fixed", False, False), ("fixed_jitter", False, True),
                                ("reset", True, False), ("reset_jitter", True, True)):
        g, m = line(3, 4, 16, 1, z, reset, jitter)
        rows[name] = dict(mean=str(m), before_redraw=str(g),
                          approx=[round(float(a), 9) for a in (m, g)])
    return dict(finite_laws=checks, rows=rows)


# Data order AB, BA, BD. The two-state masks redraw independently with r=1/2.
DATA = (P, (Q(1, 8), Q(5, 8)), P)
MASKS = list(product((0, 1), repeat=3))
TRANS = {x: [(y, Q(3**sum(a == b for a, b in zip(x, y)), 64)) for y in MASKS]
         for x in MASKS}


@cache
def block(mask, direct):
    """One offer, R=2 per hop, TTL=2 successes. Turn order A then B."""
    states = Counter({(mask, 'A', 0, 0, 0): Q(1)})
    ta, tb = (Timer(4, 4, i, False) for i in (9, 10))
    for t in range(4):
        for node, timer in [('A', ta), ('B', tb)]:
            due = timer.due(t)
            assert due == (t == 3)
            out = Counter()
            for (x, at, a, b, delay), w in states.items():
                if at != node:
                    out[x, at, a, b, delay] += w
                    continue
                assert not due
                edge = 0 if at == 'A' else 1+direct
                p = DATA[edge][x[edge]]
                a, b = a+(at == 'A'), b+(at == 'B')
                dest = 'B' if at == 'A' else ('delivered' if direct else 'ttl')
                failed = 'cap' if (a if at == 'A' else b) == 2 else at
                out[x, dest, a, b, (t+1 if dest == 'delivered' else 0)] += w*p
                out[x, failed, a, b, 0] += w*(1-p)
            states = out
        out = Counter()
        for (x, at, a, b, delay), w in states.items():
            for y, v in TRANS[x]:
                out[y, at, a, b, delay] += w*v
        states = out
    assert sum(states.values()) == 1 and all(k[1] in ('delivered', 'ttl', 'cap') for k in states)
    return states


def count_up(n, q, pinned):
    """Enumerate the hidden masks, cached reports and B's incumbent in each block."""
    states = Counter({(10, 20, int(pinned), 0, x): Q(1, 8) for x in MASKS})
    totals = Counter()
    for j in range(n):
        out = Counter()
        for (a, b, old, progress, x), w in states.items():
            via = choose_tree([10*(n+4), 10+b], int(j > 0), 15)
            assert via == 1
            choice = 1 if pinned else choose_tree([10+a, 45], old, 15)
            assert pinned or choice == int(progress == 5)
            for (y, result, u, v, delay), prob in block(x, choice).items():
                h = w*prob
                totals[result] += h
                totals["attempts"] += h*(u+v+2)
                totals["delay_sum"] += h*delay
                parent = choice if v else old
                send_a, send_b = 10+b, (45 if parent else 10+a)
                for ab, ba in product((0, 1), repeat=2):
                    chance = (q if ab else 1-q)*(q if ba else 1-q)
                    s = min(5, progress+(ab if progress % 2 == 0 else ba))
                    key = (send_a if ab else a, send_b if ba else b, parent, s, y)
                    out[key] += h*chance
        states = out
        assert sum(states.values()) == 1
    return totals


def check_loop():
    n, q = 8, Q(3, 4)
    ell = sum(comb(j, i)*q**i*(1-q)**(j-i) for j in range(n) for i in range(min(j, 4)+1))
    assert ell == Q(106043, 16384)
    x, y, mu, nu = Q(23, 32), Q(37, 64), Q(3, 2), Q(13, 8)
    results = {}
    for pinned in (False, True):
        a = count_up(n, q, pinned)
        l = 0 if pinned else ell
        assert a["delivered"] == (n-l)*x*x and a["ttl"] == l*x*y
        assert a["attempts"] == 2*n+n*mu+x*((n-l)*mu+l*nu)
        assert a["delivered"]+a["cap"]+a["ttl"] == n
        a.update({"control": 2*n, "ttl": 0})
        a["rate"] = a["delivered"]/(4*n)
        a["price"] = a["attempts"]/a["delivered"]
        a["delay"] = a["delay_sum"]/a["delivered"]
        assert a["delay"] == Q(37, 23)
        results["pinned" if pinned else "tree"] = {k: str(v) for k, v in sorted(a.items())}
    return dict(blocks_before_qualification=str(ell), missed=str(ell*x*x), **results)


if __name__ == '__main__':
    print(json.dumps(dict(status="pass", line=check_line(), loop=check_loop()), sort_keys=True))

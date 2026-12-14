"""Exact mixed-delay held optima with a bounded state even as E grows.

Queries use only integers. The optional search uses bisection. The default
run checks both ends of each stated bracket, and needs no search.
"""
import json
from functools import cache
from fractions import Fraction as F
from itertools import product

W = (1, 5, 5, 5, 5, 5, 5, 1)
M, LANES = range(8), range(3)


def normalize(z, ab, a, q, i, j):
    # q just after the last fully reported epoch. Bits known to clear
    # during either intervening epoch cannot affect any future loss.
    # Nor can bits overwritten by a compulsory fill during those holds.
    erase = ab | a
    if i >= 0:
        erase |= 1 << i
    if j >= 0:
        erase |= 1 << j
    return z, ab, a, q & ~erase, i, j


def advance(q, i, x):
    return (q | (1 << i)) & ~x if i >= 0 else q


def successors(state, lane):
    z, ab, a, q, i, j = state
    # Next report reveals C of u, B of v and A of x.
    return tuple(normalize(u, v, bit, advance(q, i, u), j, lane)
                 for u, v, bit in product((ab, ab+4), (a, a+2), (0, 1)))


def times_linear(row, s, t):
    return tuple(s*a+t*b for a, b in zip((*row, 0), (0, *row)))


@cache
def one(state):
    """Joint mass × current loss. Degree 3 in p with basis p^k(1-p)^(3-k)."""
    z, ab, a, q, i, j = state
    old = max(0, j)
    out = [[0]*4 for _ in LANES]
    for u, v in product((ab, ab+4), range(a, 8, 2)):
        row = times_linear((W[u], 32*int(z == u)), W[v], 32*int(u == v))
        full = advance(advance(q, i, u), j, v)
        for lane in LANES:
            # d = 2*bad + full + 1{change to empty live}.
            occupied = (full >> lane) & 1
            charge = int(old != lane and not occupied)
            live = (v >> lane) & 1
            draw = 32*(1+occupied) + 16*charge
            copy = 32*(2*(1-live) + occupied + charge*live)
            for k, x in enumerate(times_linear(row, draw, copy)):
                out[lane][k] += x
    return tuple(map(tuple, out))


@cache
def graph():
    roots = [normalize(z, ab, a, 0, -1, -1)
             for z, ab, a in product(M, range(4), range(2))]
    states = list(roots)
    ids = {s: i for i, s in enumerate(states)}
    links = []
    for s in states:
        choices = []
        for lane in LANES:
            nxt = successors(s, lane)
            for t in nxt:
                if t not in ids:
                    ids[t] = len(states)
                    states.append(t)
            choices.append(tuple(ids[t] for t in nxt))
        links.append(tuple(choices))
    # The first two levels are special because traffic starts with empty buffers.
    levels = [[], [], []]
    for i, s in enumerate(states):
        levels[(s[-1] >= 0) + (s[-2] >= 0)].append(i)
    return states, links, levels


def held(epochs, p):
    """One exact Bellman sweep yields optimal expected drops for many horizons."""
    assert epochs and min(epochs) >= 1 and 0 <= p <= 1
    states, links, levels = graph()
    a, b = p.numerator, p.denominator-p.numerator
    scale = 32*(a+b)
    powers = (b**3, b*b*a, b*a*a, a**3)
    val = [0 for _ in states]
    data = []
    for s in states:
        z, ab = s[:2]
        d = tuple(sum(x*y for x, y in zip(row, powers)) for row in one(s))
        data.append((d, b*W[ab]+32*a*(z == ab), b*W[ab+4]+32*a*(z == ab+4)))
    # Before step n, 'val' contains n remaining epochs. Transition u→v
    # belongs to the child's window, so only the factor z→u is outside it.
    answer = {}
    pad = 1
    for n in range(max(epochs)):
        prev = val
        val = [0 for _ in states]
        for lev, ids in enumerate(levels):
            if lev < 2 and n+lev+1 not in epochs:
                continue
            for i in ids:
                ds, w0, w1 = data[i]
                best = None
                for cost, (u,v,w,x,y,z,h,k) in zip(ds, links[i]):
                    total = (pad*cost + w0*(prev[u]+prev[v]+prev[w]+prev[x])
                             + w1*(prev[y]+prev[z]+prev[h]+prev[k]))
                    if best is None or total < best:
                        best = total
                val[i] = best
        if n+1 in epochs:
            answer[n+1] = F(sum(W[states[i][0]]*val[i] for i in levels[0]),
                            32*scale**(n+3))
        pad *= scale
    return answer


def simple(E, p):
    """Independent exact value for the observable most-recently-live rule."""
    a, b = p.numerator, p.denominator-p.numerator
    # At each boundary relabel so that priority is 0,1,2.
    states = {(0, 0, x): W[x] for x in M}
    drops, mass = 0, 32
    for t in range(E):
        row = {}
        sums = {}
        for (q, i, x), prob in states.items():
            d, z, j, y = step(q, i, x)
            drops += prob*d
            row[z,j,y] = row.get((z,j,y), 0) + prob
            sums[z,j] = sums.get((z,j), 0) + prob
        if t+1 < E:
            states = {(z,j,y): b*W[y]*prob + 32*a*row.get((z,j,y), 0)
                      for (z,j), prob in sums.items() for y in M}
            mass *= 32*(a+b)
            drops *= 32*(a+b)
            assert sum(states.values()) == mass
    return F(drops, mass)


@cache
def step(q, i, x):
    order = list(LANES)
    drops = 0
    for _ in range(3):
        j = i if not (q>>i)&1 else next((k for k in order if not (q>>k)&1), i)
        drops += int(j != i or (q>>j)&1)
        if i == j:
            q |= 1 << j
        order.sort(key=lambda k: 1-((q>>k)&1))
        q &= ~x
        i = j
    def relabel(mask):
        return sum(((mask >> j) & 1) << k for k,j in enumerate(order))
    return drops, relabel(q), order.index(i), relabel(x)


def gap(E, p):
    assert p >= F(4,5)
    return held({E}, p)[E] - simple(E, p)


def search(E, digits):
    scale = 10**digits
    lo, hi = 4*scale//5, scale
    while hi-lo > 1:
        mid = (hi+lo)//2
        if gap(E, F(mid, scale)) > 0:
            lo = mid
        else:
            hi = mid
    return lo


# Each constant is the lower endpoint in billionths. Re-evaluate both
# neighbors. No continuous claim is inferred just from this table.
BRACKETS = {
    2: 945912357, 3: 958331590, 4: 969385529, 5: 975807914,
    6: 980004525, 8: 985156151, 10: 988197570, 16: 992690986,
    20: 994170661, 32: 996373340, 50: 997685313, 64: 998193583, 100: 998845481,
}


def verify():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    from queue_epochs import recency
    states, _, levels = graph()
    assert [len(ids) for ids in levels] == [64, 192, 814]
    # Full-string oracle, no state projection, see epoch_oracle.py.
    for p, expected in [(F(0), F(115,32)), (F(1,2), F(2856989471,1073741824)),
                        (F(9,10), F(3755816341743,3355443200000)),
                        (F(31,32), F(905716053274091,1125899906842624)),
                        (F(1), F(21,32))]:
        results = held({2, 3, 4}, p)
        assert results[3] == expected and results[2] == held({2}, p)[2]
    intervals = {}
    for E, floor in BRACKETS.items():
        ps = [F(floor+i, 10**9) for i in (0, 1)]
        row, mass = recency(E)
        for end, p in enumerate(ps):
            a, b = p.numerator, p.denominator-p.numerator
            check = F(sum(x*a**k*b**(E-1-k) for k,x in enumerate(row)), mass*(a+b)**(E-1))
            assert check == simple(E, p)
            d = held({E}, p)[E]-check
            assert d > 0 if end == 0 else d < 0
        intervals[E] = [str(p) for p in ps]
    return dict(status="pass", ages=[1,2,3], states=len(states),
                levels=list(map(len, levels)), open_brackets=intervals)


if __name__ == "__main__":
    import sys
    if len(sys.argv) == 1:
        print(json.dumps(verify(), indent=2))
    else:
        print(json.dumps({int(e): search(int(e), 9) for e in sys.argv[1:]}))

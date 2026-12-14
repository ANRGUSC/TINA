"""Independent rare-refresh checks with integer Bellman bounds. No solver imports."""
from fractions import Fraction as F
from functools import cache
from itertools import product
import json

W = (1, 5, 5, 5, 5, 5, 5, 1)
M, L = range(8), (1, 2, 4)
SCALE = 10**30
DEN = 10**20
FINITE = {
    25: 11630178004711670804, 50: 11573430896993528026,
    100: 11545186263731870203, 200: 11531097428734930116,
    400: 11524061541095499552, 800: 11520545748396882597,
    1600: 11518788392081413148,
}
EQUAL = {1: 18531832467362087265, 2: 6952602083440077567, 3: 4277157812350707857}


@cache
def held_graph():
    """Keep the required run of unreported failures separately for each queue."""
    states = [(z, u, v, 0, 0, 0, 1) for z, u, v in product(M, range(4), range(2))]
    index = {s: i for i, s in enumerate(states)}
    children = []
    for z, u, v, a, b, c, i in states:
        actions = []
        for j in L:
            row = []
            for uc, vb, xa in product((0, 4), (0, 2), (0, 1)):
                na = int(not xa and (a or j == 1))
                nb = int(j == 2 or (b and not vb))
                nc = 1 if j == 4 else 2 if c == 1 or (c == 2 and not uc) else 0
                dest = (u + uc, v + vb, xa, na, nb, nc, j)
                if dest not in index:
                    index[dest] = len(states)
                    states.append(dest)
                row.append(index[dest])
            actions.append(row)
        children.append(actions)
    assert len(states) == 490
    return states, children


def held(E, S, K):
    """Values have scale SCALE times the state's integer observation mass."""
    states, children = held_graph()
    bad = {j: [sum(row[x] for x in M if not x & j) for row in K] for j in L}
    rows = []
    for (z, u, v, a, b, c, i), actions in zip(states, children):
        cost = [0, 0, 0]
        for m, n in product((u, u + 4), range(v, 8, 2)):
            w = K[z][m] * K[m][n]
            qb = b and not n & 2
            qc = (c == 1 or c == 2 and not m & 4) and not n & 4
            for t, (j, full) in enumerate(zip(L, (a, qb, qc))):
                f = bad[j][n]
                cost[t] += w * (S * full + 2 * f if i == j else S + f * (1 + full))
        choices = [(d * SCALE, *row) for d, row in zip(cost, actions)]
        rows.append((K[z][u], K[z][u + 4], choices))
    V = [0] * len(rows)
    for _ in range(E):
        V = [min(d + w * (V[a] + V[b] + V[c] + V[e])
                 + x * (V[f] + V[g] + V[h] + V[i])
                 for d, a, b, c, e, f, g, h, i in choices) // S
             for w, x, choices in rows]
    return F(sum(W[i // 8] * V[i] for i in range(64)), 32 * S * S * SCALE)


@cache
def recency(q, i, z):
    """Play three slots. Rename lanes into the new priority order."""
    order = L
    d = 0
    for _ in L:
        j = next((k for k in order if not k & q), i) if q & i else i
        if i != j or q & i:
            d += 1
        else:
            q |= j
        i = j
        order = tuple(sorted(order, key=lambda k: not k & q))
        q &= ~z

    def permute(mask):
        return sum(k for k, old in zip(L, order) if mask & old)

    return d, (permute(q), permute(i), permute(z))


def queue(E, S, K):
    states = [(0, 1, z) for z in M]
    index = {s: i for i, s in enumerate(states)}
    rows = []
    for state in states:
        d, (q, i, z) = recency(*state)
        row = []
        for x in M:
            dest = q, i, x
            if dest not in index:
                index[dest] = len(states)
                states.append(dest)
            row.append((K[z][x], index[dest]))
        rows.append((d * SCALE, row))
    V = [0] * len(rows)
    for _ in range(E):
        V = [d + sum(k * V[i] for k, i in row) // S for d, row in rows]
    return F(sum(w * y for w, y in zip(W, V)), 32 * SCALE)


def gap(E, c):
    """Approximate D_E at p=1-c/E with absolute error at most E/SCALE."""
    p = 1 - F(c) / E
    assert F(4, 5) <= p < 1
    S = 32 * p.denominator
    K = [[32 * p.numerator * (u == v) + w * (p.denominator - p.numerator)
          for v, w in enumerate(W)] for u in M]
    return held(E, S, K) - queue(E, S, K)


def finite_checks():
    for e, target in ((3, F(-571426807, 89060441849856)),
                      (4, F(1844374646488693, 576460752303423488))):
        assert abs(gap(e, F(1, 8)) - target) <= F(e, SCALE)
    center = F(11517, 100000)
    for e in range(4, 40):
        error, radius = F(e, SCALE), F(1, 20 * e)
        assert gap(e, F(1, 8)) > error
        assert gap(e, center - radius) < -error
        assert gap(e, center + radius) > error
    values = []
    for e, b in FINITE.items():
        assert gap(e, F(b, DEN)) < -F(e, SCALE)
        assert gap(e, F(b + 1, DEN)) > F(e, SCALE)
        values.append(F(2 * b + 1, 2 * DEN))
    # Descriptive extrapolation only. Each pass eliminates one power of 1/E.
    extrap = []
    for j in range(1, 5):
        values = [(2**j * y - x) / (2**j - 1) for x, y in zip(values, values[1:])]
        extrap.append(format(float(values[-1]), '.16f'))
    return {"finite_lower_numerators": FINITE, "extrapolation_only": extrap,
            "short_horizons": {"first": 4, "last": 39, "signs_checked": 108}}


def dead_checks():
    """Single recovery with no further draw, initially saturated on the dead mask."""
    def price(word):
        total = 0
        for z in range(1, 8):
            d = next(j for j, lane in enumerate(L, 1) if z & lane)
            i = 0  # On a full queue the first choice always costs at least one.
            for j in word[:d]:
                total += W[z] * (int(i != j) if z & j else 3)
                i = j
            total += W[z] * int(i != L[d - 1])
        return total

    h = {(1, 2): -11, (1, 4): -6, (2, 2): -5}
    prices = {w: price(w) for w in product(L, repeat=3)}
    for w, d in prices.items():
        assert d >= 102 + h.get(w[:2], 0) - h.get(w[1:], 0)
    assert min(prices.values()) == prices[L] == 91
    fixed = [prices[(i,) * 3] for i in L]
    assert fixed == [136, 112, 102]
    return {"ABC": prices[L], "AAA_BBB_CCC": fixed}


# Rows indexed by settled occupied count 0,1,2,3. All numerators have divisor 32.
H = ((16, 15, 0, 1), (6, 20, 5, 1), (1, 15, 15, 1), (1, 15, 15, 1))
Q = ((16, 10, 5, 1),) + H[1:]
G = (17, 13, 14, 46)


def check_rows():
    for q, i in product(M, L):
        k = q.bit_count()
        if q != 7 and (q & i or q | i != (2 << k) - 1):
            continue
        h, r = [0] * 4, [0] * 4
        g = 0
        for z in M:
            h[((q | i) & ~z).bit_count() if z else 3] += W[z]
            state = q, i, z
            for _ in range(3):
                d, state = recency(*state)
                g += W[z] * (d - 3 * (z == 0))
            a, j, x = state
            count = a.bit_count()
            assert (a == 7 if not x else (j & x and a | j == (2 << count) - 1))
            assert recency(*state) == (3 * (x == 0), state)
            r[count] += W[z]
        assert (tuple(h), tuple(r), g) == (H[k], Q[k], G[k])


def equal(d, n=16):
    """Return exact equal-age gaps conditional on 0 through n separated redraws."""
    assert isinstance(d, int) and d > 0
    loss = (45 * d - 3, 45 * d - 2, 45 * d - 1, 45 * d + 31)
    u, v = (31, 0, 0, 1), Q[0]
    gaps = [F(-5, 32)]

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b))

    for j in range(1, n + 1):
        gaps.append(gaps[-1] + F(dot(u, loss) - dot(v, G), 32**(j + 1)))
        u = tuple(dot(u, row) for row in zip(*H))
        v = tuple(dot(v, row) for row in zip(*Q))
    return tuple(gaps)


def equal_checks():
    check_rows()
    a = equal(1)
    assert (a[1] - a[0], a[2] - a[1]) == (F(215, 256), F(14365, 16384))
    for d, b in EQUAL.items():
        a = equal(d)
        for t in (0, 1):
            c = F(b + t, DEN)
            term, value = 1, a[0]
            for j, y in enumerate(a[1:], 1):
                term *= c / j
                value += term * y
            tail = F(45 * d + 31, 32) * term * c / (1 - c / len(a))
            assert value > 0 if t else value + tail < 0
    return EQUAL


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(json.dumps(dict(status="pass", denominator=DEN,
                          dead_numerators=dead_checks(), equal_lower_numerators=equal_checks(),
                          **finite_checks()), sort_keys=True))

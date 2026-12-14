"""An action-by-action certificate for delayed optimal routing at ages 1,2,3.

No floating point or assumed tie breaking. Values are multiplied by the
probability of the two partial masks given the last complete one. The
differentiation variable is x = c/32, and one step has size y = r/32.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
import json
from math import factorial, lcm

from epoch_memory import graph, ROOTS, replay, WEIGHTS as W, PORTS

# A feasible witness, one port index per node in graph() order. All actions
# are checked independently. The table need not be optimal at finite r.
POLICY = tuple(map(int,
    "0010101020101010201010102010101020101010201010102010101020101010121102"
    "1100000211000011111111001111110000221122110000221200001111111100111111"
    "0000221122110000221100001111111100112211020022112211000022110000111111"
    "1100111122000222111211221122122200020022002200110011001100110012110000"
    "0211000022110000221100001111000011110011111100001111001122112211221122"
    "1122002200220022001100220211001100221100002211000022110000221100001111"
    "0000111100111111000011110011222222112211220011002222001100201021212010"))
M = range(8)
ACT = range(3)
MODES = [(a, 0) for a in (0, 17, 22, 26, 27, 31, 32)] + [(0, 1), (27, 1)]
ORDER = len(MODES)
MAX_X = F(1, 128)


def kernel(i, j):
    """Coefficients of K(i,j) as a polynomial in y."""
    return int(i == j), W[j] - 32*(i == j)


def cost(state, port):
    z, ab, a, qs, old = state
    c = [0]*4
    for u, v, m in product((ab, ab+1), range(a, a+4), M):
        drops, _ = replay(qs[4*(u & 1)+(v & 3)], m, old, port)
        d = drops - 3*(m == 0)
        for i, t in enumerate(kernel(z, u)):
            for j, w in enumerate(kernel(u, v)):
                for k, p in enumerate(kernel(v, m)):
                    c[i+j+k] += d*t*w*p
    return c


def mode(n, a, b):
    """n-th derivative of x^b exp(-a x) at zero."""
    return (-a)**n if b == 0 else (n*(-a)**(n-1) if n else 0)


def inverse():
    mat = [[F(mode(n, *ab)) for ab in MODES] + [F(n == j) for j in range(ORDER)]
           for n in range(ORDER)]
    for i in range(ORDER):
        j = next(j for j in range(i, ORDER) if mat[j][i])
        mat[i], mat[j] = mat[j], mat[i]
        mat[i] = [v/mat[i][i] for v in mat[i]]
        for j in range(ORDER):
            if i != j:
                mat[j] = [t-mat[j][i]*u for t, u in zip(mat[j], mat[i])]
    out = [row[ORDER:] for row in mat]
    scale = lcm(*(t.denominator for row in out for t in row))
    return scale, [[int(t*scale) for t in row] for row in out]


DEN, INVERSE = inverse()


@cache
def coeff(ds):
    """Scaled expansion coefficients in the derivative-closed basis."""
    return tuple(sum(x*y for x, y in zip(row, ds)) for row in INVERSE)


def derive(cs):
    out = [-a*v for v, (a, b) in zip(cs, MODES)]
    for v, (a, b) in zip(cs, MODES):
        if b:
            out[MODES.index((a, 0))] += v
    return tuple(out)


@cache
def interval(cs):
    """Rigorous lower and upper bounds for an exponential polynomial.

    Factor off its vanishing order at zero. Retain terms through x^12,
    bounding the tail of each exponential by its first omitted term.
    """
    if not any(cs):
        return F(0), F(0)
    t = [sum(v*mode(j, *m) for v, m in zip(cs, MODES)) for j in range(13)]
    lead = next(i for i, v in enumerate(t) if v)
    rest = sum(abs(v)*F(a**(13-b), factorial(13-b)) for v, (a, b) in zip(cs, MODES))
    lo = hi = F(t[lead], factorial(lead))
    for j in range(lead+1, 13):
        s = F(t[j], factorial(j))*MAX_X**(j-lead)
        lo += min(s, 0)
        hi += max(s, 0)
    lo -= rest*MAX_X**(13-lead)
    hi += rest*MAX_X**(13-lead)
    if lead:
        lo = min(0, lo*MAX_X**lead)
        hi = max(0, hi*MAX_X**lead)
    return lo/DEN, hi/DEN


def norm(v):
    return max(map(abs, interval(v)))


def data():
    states, _, rows = graph()
    assert len(POLICY) == len(states) and states[:len(ROOTS)] == ROOTS
    for s, row in zip(states, rows):
        for _, branch in row:
            for b, (_, j) in enumerate(branch):
                assert states[j][:3] == (s[1]+(b & 1), s[2]+(b & 2), b & 4)
    edges = [[[(j, *kernel(s[0], s[1]+(b & 1))) for b, (_, j) in enumerate(branch)]
              for _, branch in row] for s, row in zip(states, rows)]
    costs = [[cost(s, a) for a in PORTS] for s in states]
    return states, edges, costs


def candidate(states, edges, costs):
    """Construct f, g from nine initial derivatives, then verify separately."""
    nodes = range(len(states))
    ok = [z & 6 == ab and z & 4 == a for z, ab, a, _, _ in states]
    inc = sorted((i for i in nodes if not ok[i]),
                 key=lambda i: sum(p for _, p, _ in edges[i][0]))
    next_good = {}
    for i in nodes:
        if ok[i]:
            j, = [j for j, p, _ in edges[i][POLICY[i]] if p and ok[j]]
            next_good[i] = j
    fixed = [i for i, j in next_good.items() if i == j]
    assert (len(inc), len(fixed)) == (420, 28)
    f = [0]*len(states)
    for _ in range(5):
        f = [min(costs[i][a][0]+sum(p*f[j] for j, p, _ in edges[i][a])
                 for a in ACT) for i in nodes]
    fs, gs = [], []
    for n in range(ORDER):
        g = [None]*len(states)
        df = [0]*len(states)

        def source(i):
            a = POLICY[i]
            return (costs[i][a][1] if n == 0 else 0) + sum(
                d*f[j] + (g[j] if p and not ok[j] else 0) for j, p, d in edges[i][a])

        def follow(i):
            if g[i] is None:
                j = next_good[i]
                follow(j)
                df[i] = df[j]
                g[i] = source(i)+g[j]-df[i]

        for i in inc:
            g[i] = source(i)
        for i in fixed:
            df[i] = source(i)
            g[i] = 0
        for i in next_good:
            follow(i)
        fs.append(f)
        gs.append(g)
        f = df
    return ([coeff(x) for x in zip(*fs)], [coeff(x) for x in zip(*gs)])


def prove():
    states, edges, costs = data()
    f, g = candidate(states, edges, costs)
    df, dg = list(map(derive, f)), list(map(derive, g))
    ddf = list(map(derive, df))
    totals = Counter()
    gap = []
    for i, row in enumerate(edges):
        for a, branch in enumerate(row):
            c0, c1, _, _ = costs[i][a]
            low = tuple((c0*DEN if k == 0 else 0)-f[i][k]+sum(
                p*f[j][k] for j, p, _ in branch) for k in range(ORDER))
            high = tuple((c1*DEN if k == 0 else 0)-g[i][k]-df[i][k]+sum(
                p*g[j][k]+d*f[j][k] for j, p, d in branch) for k in range(ORDER))
            if a == POLICY[i]:
                assert not any(low) and not any(high)
            if interval(high)[0] < 0:
                assert interval(low)[0] > 0, (i, a, interval(low), interval(high))
                gap.append(interval(low)[0]/(-interval(high)[0]))
                totals["needs_small_step"] += 1
            else:
                assert interval(low)[0] >= 0, (i, a, interval(low))
                totals["both_zero" if not any(low+high) else "both_nonnegative"] += 1
    assert min(gap) >= F(1, 640)
    assert totals == dict(both_zero=818, both_nonnegative=544, needs_small_step=108)
    initial = [F(sum(W[s[0]]*x[k] for s, x in zip(ROOTS, f)), DEN) for k in range(ORDER)]
    assert initial == [12+F(55, 27)-F(345, 289)-F(570, 121), F(345, 289),
                       F(570, 121), 0, -F(55, 27), 0, 0, 32*F(184469, 2992), 0]
    bounds = error(states, edges, costs, f, g, df, dg, ddf)
    return dict(status="pass", states=len(states), action_rows=sum(totals.values()),
                comparisons=totals, modes=MODES, initial=list(map(str, initial)),
                finite_bounds=bounds)


def error(states, edges, costs, f, g, df, dg, ddf):
    """Explicit finite error via report-weighted maxima and a short prefix."""
    nodes = range(len(states))
    ymax = F(1, 640)

    def total(v):
        z = Counter()
        for s, value in zip(states, v):
            z[s[:3]] = max(z[s[:3]], value)
        assert len(z) == 64
        return sum(W[q[0]]*u for q, u in z.items())/F(32)

    def branch_bound(i, a, vec):
        c2, c3 = costs[i][a][2:]
        return abs(c2 + sum(d*vec[j] for j, _, d in edges[i][a])) + abs(c3)*ymax

    # Exact zero and first-order terms for horizons 0,...,5.
    b = h = [0]*len(states)
    prefix = 0
    for _ in range(5):
        bv, hv, remainder = [], [], []
        for i, row in enumerate(edges):
            terms = [(costs[i][a][0]+sum(p*b[j] for j, p, d in branch),
                      costs[i][a][1]+sum(d*b[j]+p*h[j] for j, p, d in branch))
                     for a, branch in enumerate(row)]
            u, v = min(terms)
            assert all(x+ymax*y >= u+ymax*v for x, y in terms)
            bv.append(u)
            hv.append(v)
            remainder.append(max(branch_bound(i, a, h) for a in ACT))
        b, h = bv, hv
        prefix += total(remainder)

    def at_zero(cs):
        return F(sum(t for t, (_, k) in zip(cs, MODES) if k == 0), DEN)

    assert list(map(at_zero, f)) == b
    init = total([abs(t-5*at_zero(d)-at_zero(v)) for t, d, v in zip(h, df, g)])
    prefix += total([F(25, 2)*norm(u)+5*norm(v) for u, v in zip(ddf, dg)])

    def residual(i, a):
        c2, c3 = costs[i][a][2:]
        # Compare against the second derivative and first derivative at x.
        q = tuple((2*c2*DEN if k == 0 else 0)-ddf[i][k]-2*dg[i][k]+sum(
            2*d*g[j][k] for j, p, d in edges[i][a]) for k in range(ORDER))
        return norm(q)/2 + ymax*(abs(c3)+norm(derive(ddf[i]))/6+norm(derive(dg[i]))/2)

    step = total([max(residual(i, a) for a in ACT) for i in nodes])
    final = norm(tuple(sum(W[s[0]]*x[k] for s, x in zip(ROOTS, g)) for k in range(ORDER)))/32
    v = [(init+final)/32, prefix/1024, step/1024]
    assert all(t < bound for t, bound in zip(v, (F(3, 2), 91, 14)))
    return dict(linear_r="3/2", first_five_r2=91, each_later_r2=14,
                exact_bounds=list(map(str, v)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(json.dumps(prove(), indent=2, sort_keys=True))

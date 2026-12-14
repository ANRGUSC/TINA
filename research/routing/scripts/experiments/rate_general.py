"""Exact finite vs geometric clocks on a two-route network, and a top-floor test."""
from fractions import Fraction as Q
from itertools import product
import json

# Source, cheap live, cheap outage, premium. A row names its normal
# successor, innovation successor, expected deliveries and attempts.
MENU = (
    ((1, 0, 0, 0), (3, 0, 0, 0)),
    ((2, 3, 1, 2), (2, 1, 0, 0)),
    ((1, 1, 0, 0),),
    ((3, 0, Q(1, 2), 2), (3, 3, 1, 5)),
)
N = len(MENU)
I = tuple(tuple(Q(i == j) for j in range(N)) for i in range(N))
ZERO = (Q(0),) * N
POLICIES = tuple(product(*MENU))
DIRECTIONS = ((1, 0), (-1, 0), (0, 1), (0, -1), (2, -1), (3, -1), (4, -1), (5, -1), (13, -2), (61, -10))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def combine(a, u, b, v):
    return tuple(a*x + b*y for x, y in zip(u, v))


def norm(v):
    return max(map(abs, v))


def plus(a, u, b, v):
    return tuple(combine(a, x, b, y) for x, y in zip(u, v))


def times(u, v):
    cols = tuple(zip(*v))
    return tuple(tuple(dot(row, col) for col in cols) for row in u)


def inv(m):
    rows = [x + y for x, y in zip(m, I)]
    for j in range(N):
        p = next(i for i in range(j, N) if rows[i][j])
        rows[j], rows[p] = rows[p], rows[j]
        rows[j] = tuple(x / rows[j][j] for x in rows[j])
        for i in range(N):
            if i != j:
                rows[i] = combine(1, rows[i], -rows[i][j], rows[j])
    result = tuple(row[N:] for row in rows)
    assert times(m, result) == I
    return result


def row_norm(m):
    return max(sum(map(abs, row)) for row in m)


def discounted(policy, c, e, k):
    """Return the two phase resolvents. Check both perturbation identities."""
    p = tuple(I[a] for a, _, _, _ in policy)
    z = tuple(I[b] for _, b, _, _ in policy)
    a = plus(1, I, -1, p)
    b = plus(c, z, -c, p)
    C = plus(k, I, -1, b)
    # Two steps enter a closed class and the only possible period is two.
    p2 = times(p, p)
    pi = plus(Q(1, 2), p2, Q(1, 2), times(p2, p))
    assert times(pi, pi) == times(p, pi) == times(pi, p) == pi
    g = plus(1, inv(plus(1, a, 1, pi)), -1, pi)
    assert times(a, g) == times(g, a) == plus(1, I, -1, pi)
    now = inv(plus(e, a, 1, C))
    limit = times(inv(plus(k, I, -1, times(pi, b))), pi)
    assert times(times(pi, C), limit) == times(times(limit, C), pi) == pi
    for r in (now, limit):
        assert all(min(row) >= 0 and k*sum(row) == 1 for row in r)
    for x, y in ((now, limit), (limit, now)):
        m = times(times(plus(1, I, -1, times(x, C)), g), plus(1, I, -1, times(C, y)))
        assert m == plus(e, now, -e, limit)
    return now, limit, row_norm(g), row_norm(b)


def projected(d, row):
    return dot(d, row[2:])


def step(d, c, e, f, actions):
    return max(projected(d, row) + (e-c)*f[row[0]] + c*f[row[1]] for row in actions)


def clock(d, c, e, k, resolvents, finite):
    f = ZERO
    witnesses = set()
    for _ in range(k):
        rows = []
        for policy, r in zip(POLICIES, resolvents):
            h = tuple(projected(d, row) + k*x for row, x in zip(policy, f))
            rows.append(tuple(dot(row, h) for row in r))
        w = tuple(map(max, zip(*rows)))
        assert w in rows  # A single stationary selection works at all states.
        witnesses.add(rows.index(w))
        if finite:
            assert all((e+k)*w[s] == k*f[s] + step(d, c, e, w, actions)
                       for s, actions in enumerate(MENU))
        f = w
    return f, len(witnesses)


def run(c, e, k):
    models = [discounted(policy, c, e, k) for policy in POLICIES]
    now, limit, groups, slopes = zip(*models)
    max_policies = 0
    for d in DIRECTIONS:
        m = max(abs(projected(d, row)) for actions in MENU for row in actions)
        u = ZERO
        for _ in range(e):
            u = tuple(step(d, c, e, u, actions) / e for actions in MENU)
        v, _ = clock(d, c, e, k, now, True)
        w, count = clock(d, c, e, k, limit, False)
        max_policies = max(max_policies, count)
        assert norm(combine(1, u, -1, v))**2 <= m*m*(Q(1, k)+Q(1, e))
        assert e * norm(combine(1, v, -1, w)) <= k * max(groups)*(2+max(slopes))**2*m
        if d == (1, 0):
            assert w[0] == 1
            assert u[0] == 1 - (1 - (Q(c) / e)**e) / (e-c)
    return max_policies


def edge(e):
    # A delivers on even dates only and B only on odd dates, starting at 1.
    a, b = e//2, e-e//2
    p = Q(0) if 2*a == e else Q(1, 2)
    assert (1-p)*a + p*b == Q(e, 2)
    ratio = (2*(1-p)*a + 4*p*b) / Q(e, 2)
    assert ratio == (2 if e % 2 == 0 else 3 + Q(1, e))
    return str(ratio)


def main():
    cases = [run(c, e, k) for c, e, k in product((0, Q(1, 8), 1), (7, 31), (1, 4, 16))]
    assert max(cases) > 1
    print(json.dumps({
        "stationary_selections": len(POLICIES),
        "matrix_checks": len(cases)*len(POLICIES),
        "direction_checks": len(cases)*len(DIRECTIONS),
        "most_distinct_phase_witnesses": max(cases),
        "top_floor": {e: edge(e) for e in (1, 2, 3, 16, 17, 100, 101)},
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

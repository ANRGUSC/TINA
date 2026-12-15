"""Exact first-switch tests for 3/4 -> 1/4, alternative 1/2. No added sensors."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json

from tree_kernel import Estimate, choose_tree
from tree_sim import simulate, tape

INITIAL = (10, 0, 0)
H = 10


@cache
def sample(W, gain, mode, state, ack):
    e, n, s = state
    estimator = Estimate(e=e, W=W, gain=gain, mode=mode, failure=50)
    estimator.n, estimator.s = n, s
    estimator.data(ack)
    return estimator.e, estimator.n, estimator.s


def window(W, gain, margin, mode):
    """The outgoing detector state is None at a switch."""
    def step(state, ack):
        z = sample(W, gain, mode, state, ack)
        if choose_tree([z[0], 20], 0, margin):
            return None
        return z if gain else INITIAL
    return INITIAL, step


def threshold(level, reflected=True):
    def step(s, ack):
        nxt = max(0, s - int(reflected)) if ack else s + 1
        return nxt if nxt < level else None
    return 0, step


def graph(rule):
    """All nonabsorbing states reachable before the alarm."""
    start, step = rule
    states, indexes, rows = [start], {start: 0}, []
    for s in states:
        row = []
        for x in (0, 1):
            z = step(s, x)
            if z is not None and z not in indexes:
                indexes[z] = len(states)
                states.append(z)
            row.append(indexes.get(z))
        rows.append(row)
    return rows


def times(rows, ack_parts):
    """Exact solution of 4t_i - sum_x parts(x)t_ij = 4. None denotes infinity."""
    n = len(rows)
    a = [defaultdict(Q, {n: Q(4)}) for _ in rows]
    for i, row in enumerate(rows):
        a[i][i] = Q(4)
        for j, w in zip(row, (4 - ack_parts, ack_parts)):
            if j is not None:
                a[i][j] -= w
    for i in range(n):
        # Transient-chain matrices have strictly positive elimination pivots.
        if not a[i][i]:
            return None
        for j in range(i + 1, n):
            if a[j].get(i):
                ratio = a[j].pop(i) / a[i][i]
                for k, value in a[i].items():
                    if k > i:
                        a[j][k] -= ratio * value
    t = [Q(0)] * n
    for i in reversed(range(n)):
        t[i] = (a[i][n] - sum(x*t[j] for j, x in a[i].items() if i < j < n)) / a[i][i]
    for i, row in enumerate(rows):
        assert 4*t[i] == 4 + sum(w*t[j] for j, w in zip(row, (4-ack_parts, ack_parts))
                                 if j is not None)
    return t


def renewal(rule):
    rows = graph(rule)
    good, bad = times(rows, 3), times(rows, 1)
    assert (good is None) == (bad is None)
    if good is None:
        return dict(states=len(rows), rate=0, arl=None, delay=None, worst=None, failures=None)
    return dict(states=len(rows), rate=1/good[0], arl=good[0], delay=bad[0],
                worst=max(bad), failures=Q(3, 4)*max(bad))


def finite(rule, rho, horizon=H):
    """(P(false), E[failed attempts after change]), integer weights over active states."""
    c, d = rho.numerator, rho.denominator
    den = 4*d
    start, step = rule
    mass = {start: (1, 0)}
    false = misses = 0
    for t in range(1, horizon+1):
        false *= den
        misses *= den
        new = defaultdict(lambda: [0, 0])
        for s, (u, v) in mass.items():
            a, b = (d-c)*u, c*u+d*v
            misses += 3*b
            if t == horizon:
                continue
            for ack, (g, k) in enumerate(((a, 3*b), (3*a, b))):
                z = step(s, ack)
                if z is None:
                    false += g
                else:
                    new[z][0] += g
                    new[z][1] += k
        mass = new
    return Q(false, den**horizon), Q(misses, den**horizon)


def lower(points):
    """Decreasing lower convex chain sorted by false alarms. Drop collinear interiors."""
    result = []
    for x, y in sorted(points):
        if result and (x == result[-1][0] or y >= result[-1][1]):
            continue
        while len(result) >= 2:
            (a, b), (c, d) = result[-2:]
            if (c-a)*(y-d) > (d-b)*(x-c):
                break
            result.pop()
        result.append((x, y))
    return result


def optimal(rho, horizon=H):
    """Bayes frontier, mandatory first sample. Prefix weights have denominator (4d)^t."""
    c, d = rho.numerator, rho.denominator
    den = 4*d

    def visit(t, u, v):
        if t == horizon:
            return [(0, 0)]
        good, bad = (d-c)*u, c*u+d*v
        miss = 3*bad*den**(horizon-t-1)
        f, s = visit(t+1, good, 3*bad), visit(t+1, 3*good, bad)
        points = [(x+z, y+w+miss) for x, y in f for z, w in s]
        if t:
            points.append((u*den**(horizon-t), 0))
        return lower(points)
    return [(Q(x, den**horizon), Q(y, den**horizon)) for x, y in visit(0, 1, 0)]


def mix(chain, alpha):
    """Exact optimum with false probability <= alpha. Return exposures and right weight."""
    if alpha >= chain[-1][0]:
        return chain[-1][1], chain[-1], chain[-1], Q(0)
    for left, right in zip(chain, chain[1:]):
        if left[0] <= alpha <= right[0]:
            w = (alpha-left[0]) / (right[0]-left[0])
            return left[1]*(1-w)+right[1]*w, left, right, w
    raise ValueError("budget too small")


def frontier(rho, alpha=Q(1, 10)):
    bayes = optimal(rho)
    grid = {}
    for args in product(range(1, 6), range(11), range(31), ("fixed", "retain")):
        grid.setdefault(finite(window(*args), rho), args)
    family = lower(grid)
    cusum = {finite(threshold(h), rho): h for h in range(1, H+1)}
    counter = {finite(threshold(h, False), rho): h for h in range(1, H+1)}
    assert all(y >= mix(bayes, x)[0] for x, y in grid.keys() | cusum.keys() | counter.keys())

    def report(pool):
        val, l, r, w = mix(lower(pool), alpha)
        return dict(failures=val, delay=val*Q(4, 3), left=pool[l], right=pool[r],
                    endpoints=[l, r], weight=w)

    x, y = finite(threshold(2), rho)
    assert (x, y) == finite(window(1, 9, 26, "fixed"), rho)
    ag, fg = finite(window(5, 1, 15, "retain"), rho)
    aq, fq = finite(window(5, 1, 0, "retain"), rho)
    val, l, r, w = mix(bayes, alpha)
    assert l[0] <= alpha <= r[0]
    out = dict(alpha=alpha, distinct_grid=len(grid), grid_vertices=len(family),
               bayes_vertices=len(bayes), bayes=dict(failures=val, delay=val*Q(4, 3),
                                                      endpoints=[l, r], weight=w),
               window=report(grid), cusum=report(cusum), counter=report(counter),
               level2=dict(false=x, failures=y, optimum=mix(bayes, x)[0]),
               default_tree=dict(false=ag, failures=fg, optimum=mix(bayes, ag)[0]),
               default_local=dict(false=aq, failures=fq, optimum=mix(bayes, aq)[0]))
    for name in ("window", "cusum", "counter"):
        assert out[name]["failures"] >= val
    return out


def exhaustive(rho, horizon=4):
    """Independent sanity test. Enumerate pure stopping trees and latent change times."""
    def rules(t):
        if t == horizon:
            return [None]
        kids = rules(t+1)
        return ([None] if t else []) + list(product(kids, repeat=2))

    def score(policy):
        a = f = Q(0)
        for word in product((0, 1), repeat=horizon):
            t, node = 0, policy
            while node is not None:
                node = node[word[t]]
                t += 1
            for nu in range(1, horizon+2):
                prob = (1-rho)**(nu-1)*(rho if nu <= horizon else 1)
                for i, x in enumerate(word, 1):
                    prob *= Q(3 if bool(x) == (i < nu) else 1, 4)
                a += prob*(t < nu and t < horizon)
                f += prob*word[nu-1:t].count(0)
        return a, f

    policies = rules(0)
    assert lower(map(score, policies)) == optimal(rho, horizon)
    return len(policies)


def packet_checks():
    cases = [(1, 9, 26, "fixed"), (5, 1, 15, "retain"), (5, 1, 0, "retain")]
    count = 0
    for word in product((0, 1), repeat=9):
        outcomes = [(x, 1, 1, 1) for x in word+(1,)]
        frames = tape(10, 0, outcomes=outcomes, arrivals=[5]+[1]*9)
        for W, gain, m, mode in cases:
            s, step = window(W, gain, m, mode)
            expected = 10
            for i, x in enumerate(word, 1):
                s = step(s, x)
                if s is None:
                    expected = i
                    break
            if gain == 9:
                assert expected == next((i for i in range(2, 10) if word[i-2:i] == (0, 0)), 10)
            for R in (1, 30):
                result = simulate(frames, "tree" if m else "local", direct=True,
                                  K=5, R=R, W=W, gain=gain, mode=mode, margin=m,
                                  initial=(10, 20), trace=True)
                first = next((z["t"] for z in result["trace"] if z["end_parent"] == "B"), 10)
                assert first == expected
                assert result["holds"][0] == 0
                count += 1
        # Actual residual packet count on the incumbent with one arrival per frame.
        kept = tape(10, 0, outcomes=outcomes, arrivals=[1]*10)
        result = simulate(kept, "tree", direct=True, K=6, R=6, gain=0, trace=True)
        for i, z in enumerate(result["trace"], 1):
            assert z["after"][0] == word[:i].count(0)
            if z["after"][0] == 5:
                break
        count += 1
    # The pinned margin needs ten attempts. Either bit at attempt ten gives sample 100.
    for bit, R in product((0, 1), (1, 30)):
        frames = tape(11, 0, arrivals=[5]+[1]*10,
                      outcomes=[(x, 1, 1, 1) for x in (0,)*9+(bit, 1)])
        result = simulate(frames, "tree", direct=True, K=5, R=R, initial=(10, 20), trace=True)
        log = result["trace"]
        assert [z["end_parent"] for z in log] == ["A"]*10+["B"]
        assert [log[t]["end_estimates"][0] for t in (8, 9)] == [34, 40]
        count += 1
    return count


def potential(h):
    good = lambda s: 3*(3**h - 3**s) - 2*(h-s)
    bad = lambda s: 2*(h-s) - Q(1, 3**s) + Q(1, 3**h)
    phi = lambda s: 3**s * bad(s) - good(s) if s < h else Q(0)
    for s in range(h+2):
        rhs = 3**s - (bad(0)/2 if s == 0 else 0) - 1
        rhs += (phi(s+1) + 3*phi(max(0, s-1)))/4
        assert phi(s) <= 0 and phi(s) <= rhs
        assert (phi(s) == rhs) == (s <= h)
    r = renewal(threshold(h))
    assert r["arl"] == good(0) and r["worst"] == bad(0)
    assert good(0) % 4 == 0


def same_stopping_rule(left, right):
    """Product of two automata. Reject at the first mismatched absorbing edge."""
    initial = left[0], right[0]
    states, seen = [initial], {initial}
    for x, y in states:
        for ack in (0, 1):
            a, b = left[1](x, ack), right[1](y, ack)
            if (a is None) != (b is None):
                return False
            if a is not None and (a, b) not in seen:
                states.append((a, b))
                seen.add((a, b))
    return True


def matches():
    """Only W=1 fixed remains after the two prefix obstructions in the proof."""
    classified = {}
    for g, m in product(range(1, 11), range(30)):
        start, step = window(1, g, m, "fixed")
        state, seen = start, set()
        while state is not None and state not in seen:
            seen.add(state)
            state = step(state, 0)
        h = len(seen)
        if state is None and same_stopping_rule((start, step), threshold(h)):
            classified.setdefault(h, {}).setdefault(g, []).append(m)
    expected = {
        1: {g: list(range(4*g-10)) for g in range(3, 11)},
        2: {g: list(range(lo, hi+1)) for g, (lo, hi) in enumerate(
            ((13, 14), (16, 19), (18, 22), (20, 25), (23, 27), (26, 28)), 4)},
        3: {4: [19, 20]}}
    assert classified == expected
    return classified


def checks():
    for h in range(1, 13):
        potential(h)
    rules = {"level2": threshold(2), "counter5": threshold(5, False),
             "tree": window(5, 1, 15, "retain"), "local": window(5, 1, 0, "retain"),
             "tuned": window(1, 9, 26, "fixed"), "block": window(2, 10, 0, "fixed"),
             "frozen": window(5, 0, 0, "retain")}
    rows = {n: renewal(rule) for n, rule in rules.items()}
    for n in ("tuned", "level2", "counter5"):
        assert rows[n]["arl"] == 20
    assert rows["tuned"]["failures"] == rows["level2"]["failures"] == Q(7, 3)
    assert rows["counter5"]["failures"] == 5
    assert rows["frozen"]["rate"] == 0
    for name, h in (("tree", 12), ("local", 8)):
        other = renewal(threshold(h))
        assert other["arl"] > rows[name]["arl"] and other["worst"] < rows[name]["worst"]
    rates = (Q(1, 32), Q(1, 8), Q(1, 4))
    return dict(status="pass", horizon=H, renewal=rows, matches=matches(),
                pure_trees=exhaustive(Q(1, 8)),
                packet_runs=packet_checks(), hazards={str(x): frontier(x) for x in rates})


if __name__ == "__main__":
    print(json.dumps(checks(), default=str, sort_keys=True))

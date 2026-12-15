"""Exact checks of delayed path feedback, using the full four-bit Markov chain."""
from fractions import Fraction as F
from functools import lru_cache
import json


def kernel(bits, r):
    """Integer weights, one row per physical mask. A redraw can copy the bit."""
    f, d = r.numerator, 2*r.denominator
    ix = range(1 << bits)
    by_distance = [f**h * (d-f)**(bits-h) for h in range(bits+1)]
    return [[by_distance[(x ^ y).bit_count()] for y in ix] for x in ix]


def apply(k, v):
    return tuple(sum(a*b for a, b in zip(row, v)) for row in k)


def forecasts(k, lag):
    """Evolve indicators forward without using the analytic correlation."""
    g = [tuple(int((x & m) == m) for x in range(16)) for m in (3, 12)]
    for _ in range(lag):
        g = [apply(k, col) for col in g]
    return g


def filter_by_age(r, n):
    """Probability of one good bit conditional on failure since the last success."""
    q, a = r/2, 1-r/2
    u, v = q*q, 2*a*q
    p = {}
    for j in range(1, n+1):
        p[j] = v/(u+v)
        u, v = a*a*u+a*q*v, 2*a*q*u+(a*a+q*q)*v
    return p


def histories(r, length=10):
    """All observation strings from stationarity. Keep the two link identities."""
    k = kernel(2, r)
    cells = {(): (1, 1, 1, 1)}
    for _ in range(length):
        new = {}
        for path, weights in cells.items():
            a, b, c, d = apply(k, weights)  # kernel symmetric
            new[path+(0,)] = (a, b, c, 0)
            new[path+(1,)] = (0, 0, 0, d)
        cells = new
    p = filter_by_age(r, length)
    assert all(p[j] > p[j+1] for j in range(1, length))
    for path, weights in cells.items():
        if path[-1]:
            assert sum(weights[:3]) == 0
        else:
            prob = F(weights[1]+weights[2], sum(weights))
            if 1 in path:
                assert prob == p[path[::-1].index(1)]
            else:
                assert prob < p[length-1]
    return len(cells)


def solve(rows):
    """Exact Gauss-Jordan solution of an augmented system."""
    a = [list(map(F, row)) for row in rows]
    for j in range(len(a)):
        i = next(i for i in range(j, len(a)) if a[i][j])
        a[i], a[j] = a[j], a[i]
        a[j] = [v/a[j][j] for v in a[j]]
        for i in range(len(a)):
            if i != j and a[i][j]:
                a[i] = [v-a[i][j]*u for v, u in zip(a[i], a[j])]
    return [row[-1] for row in a]


def stationary(k, lag, period=None):
    """Forward balance for most recent success, choosing A on simultaneous ties.

    Condition on current mask. Solve one-period balance equations on the 16
    probabilities of choosing A just before a period. With period=None both
    paths are observed every epoch. Otherwise only the first two dates probe.
    """
    d = sum(k[0])
    length = period or 1
    ix = range(16)

    def reset(x, j):
        if (period is None or j == 0) and x & 3 == 3:
            return 1
        if (period is None or j == 1) and x & 12 == 12:
            return 0
        return None

    # Affine update, last column constant. Common denominator d**(j+1).
    identity = [[int(x == y) for y in range(17)] for x in ix]
    m = identity
    for j in range(length):
        m = list(zip(*(apply(k, col) for col in zip(*m))))
        for x in ix:
            bit = reset(x, j)
            if bit is not None:
                m[x] = [0]*16 + [bit*d**(j+1)]
    start = solve([[d**length*i-v for i, v in zip(row[:16], eq)] + [eq[-1]]
                   for row, eq in zip(identity, m)])
    f = start
    g, h = forecasts(k, lag)
    total = 0
    for j in range(length):
        nxt = apply(k, f)
        f = [nxt[x]/d if reset(x, j) is None else F(reset(x, j)) for x in ix]
        assert all(0 <= w <= 1 for w in f)
        # Forced scans at decision time t, not at the cutoff s=t-lag.
        phase = (j+lag) % length
        if period is not None and phase < 2:
            total += sum((g, h)[phase])
        else:
            total += sum(w*a+(1-w)*b for w, a, b in zip(f, g, h))
    assert f == start
    return F(total, 16*length*d**lag), F(sum(map(max, zip(g, h))), 16*d**lag)


def adaptive(k, lag, epochs, period=None):
    """Optimize actual delayed feedback by branching on every possible receipt.

    Keep mask weights at the cutoff before the next receipt. A pending command
    of -1 precedes traffic. If period is supplied, evaluate the finite scan rule.
    """
    d, g = sum(k[0]), forecasts(k, lag)

    @lru_cache(None)
    def value(n, w, pending, winner):
        if not n:
            return 0
        total = 0
        head = pending[0]
        for ack in ((0, 1) if head >= 0 else (-1,)):
            if head < 0:
                post = w
            else:
                m = (3, 12)[head]
                post = tuple(c if ((x & m) == m) == ack else 0 for x, c in enumerate(w))
            actions, chosen = (0, 1), winner
            if period:
                if ack == 1 and (epochs-n-lag) % period < 2:
                    chosen = head
                j = (epochs-n) % period
                actions = (j if j < 2 else chosen,)
            rewards = {i: sum(a*b for a, b in zip(post, g[i])) for i in actions}
            if n == 1:
                total += max(rewards.values())
                continue
            nxt = apply(k, post)
            # An action whose ACK arrives after traffic cannot affect later choices.
            total += max(rewards[i]*d**(n-1)
                         + value(n-1, nxt, pending[1:]+(i if n > lag else -1,), chosen)
                         for i in actions)
        return total

    answer = value(epochs, (1,)*16, (-1,)*lag, 0)
    value.cache_clear()
    return F(answer, 16*epochs*d**(epochs-1+lag))


def bounds(r, lag, length, epochs=None):
    """Lower and upper bounds on all-path history minus actual optimum."""
    q, a, z = r/2, 1-r/2, (1-r)**lag
    m, p = (lag+1)//2, filter_by_age(r, lag+1)
    assert 1 <= length <= lag
    g = z*(1+z)/2
    c = z*(1-z)*(p[m]-p[lag+1])/2
    loss = 2*m*q*a**(4*lag-1)*min(c, g*length*q/a)
    lo = a**(4*(length-1))*loss/(8*(1+length*loss/g))
    scan = max(length, 2)
    hi = z*(F(2, scan)+2*r*(scan-1))
    if epochs is not None:
        lo *= F(max(epochs-2*lag-length+1, 0), epochs)
        hi += z*(lag+scan+1+4/r)/epochs
    return lo, hi


def checks():
    words = cases = finite = 0
    example = {}
    for r in (F(1, 2), F(1, 3), F(2, 3), F(1, 16), F(1, 256)):
        k = kernel(4, r)
        q = r/2
        words += histories(r)
        for lag in (1, 2, 3, 8, 16):
            z = (1-r)**lag
            d = (1-2*q)/(4-5*q+2*q*q)
            gift, full = stationary(k, lag)
            assert full == F(1, 4)+3*z/16
            assert full-gift == (1-d)*z*(1-z)/16 > 0
            length = min(lag, 16)
            lo, hi = bounds(r, lag, length)
            scan, _ = stationary(k, lag, max(length, 2))
            assert 0 < lo <= gift-scan <= hi
            cases += 1
            if lag <= 3:
                n = 8
                best = adaptive(k, lag, n)
                sampled = adaptive(k, lag, n, 3)
                lo, hi = bounds(r, lag, min(2, lag), n)
                assert F(1, 4) <= best < gift and sampled <= best
                assert lo <= gift-best <= hi
                finite += 1
                if (r, lag) == (F(1, 2), 2):
                    example = dict(r=str(r), lag=lag, full=str(full), both=str(gift),
                                   adaptive_8=str(best), scan_3_at_8=str(sampled))
    scaled = {str(z): str(F(1, 4)+(9*z+3*z*z)/64) for z in (F(0), F(1, 2), F(1))}
    assert scaled == {"0": "1/4", "1/2": "85/256", "1": "7/16"}
    return dict(status="pass", words=words, stationary_pairs=cases,
                adaptive_horizons=finite, example=example, scaled_by_z=scaled)


if __name__ == "__main__":
    print(json.dumps(checks(), indent=2, sort_keys=True))

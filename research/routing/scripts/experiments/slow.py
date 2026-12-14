"""Posterior checks for an exceptionally old third report.

Group hidden mask paths by the actual visible transcript. Compare every
frozen action word with the analytic threshold and enclose the scaled
crossing using rational Taylor bounds.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
import json

W = (1, 5, 5, 5, 5, 5, 5, 1)
MASKS = range(8)
LANES = (1, 2, 4)
DIGITS = 10**12


@cache
def outcome(mask, installed, actions):
    q, loss = 0, 0
    for lane in actions:
        loss -= 3*(mask == 0)
        for _ in range(3):
            if lane != installed or q & lane:
                loss += 1
            else:
                q |= lane
            installed = lane
            q &= ~mask
    return loss


@cache
def words(pair, installed, E):
    # The only remaining ambiguity is the third bit.
    return tuple((outcome(pair, installed, actions),
                  outcome(pair+4, installed, actions))
                 for actions in product(LANES, repeat=E))


def histories(length, r):
    """Visible pair on each date plus the initial complete mask."""
    b, d = r.numerator, r.denominator
    kernel = [[32*(d-b)*(m == z)+b*W[m] for m in MASKS] for z in MASKS]
    mass = defaultdict(lambda: [0, 0])
    for path in product(MASKS, repeat=length+1):
        prob = W[path[0]]
        for z, m in zip(path, path[1:]):
            prob *= kernel[z][m]
        if prob:
            history = path[0], tuple(x & 3 for x in path)
            mass[history][path[-1] >> 2] += prob
    total = 32*(32*d)**length
    assert sum(sum(v) for v in mass.values()) == total
    return mass, total


def check_histories(length, r, E):
    p = 1-r
    q = p+F(3, 16)*r
    table, total = histories(length, r)
    hits = [0, 0, 0]
    for installed in (1, 2):
        scores = 0
        for (z, pairs), (lo, hi) in table.items():
            u = pairs[-1]
            # Blind comparison of every deterministic command word.
            best = min(a*lo+b*hi for a, b in words(u, installed, E))
            if u:
                action = installed if u & installed else u & -u
                witness = (action,)*E
            else:
                x = F(lo, lo+hi)
                predicted = F(1, 6)
                if not any(pairs):
                    predicted += ((z == 0)-F(1, 6))*(p/q)**length
                assert x == predicted
                hits[(3*lo > 2*(lo+hi)) - (3*lo < 2*(lo+hi)) + 1] += 1
                witness = ((1, 2)+(4,)*(E-2) if 3*x > 2 else (4,)*E)
            achieved = outcome(u, installed, witness)*lo
            achieved += outcome(u+4, installed, witness)*hi
            assert achieved == best
            scores += best
        g = max(F(0), 5*p**length - 3*q**length)
        assert F(32*scores, total) == 14-g
    return len(table), hits


def exponential(x):
    """At x <= 8 all omitted terms decrease beyond order 60."""
    assert 0 <= x <= 8
    z = t = F(1)
    for j in range(1, 61):
        t *= -x/j
        z += t
    return z - t*x/61, z


def bounds(alpha, c):
    x = alpha*c
    u, v = exponential(x)
    w, z = exponential(F(13, 16)*x)
    small, large = max(0, 5*u-3*z), max(0, 5*v-3*w)
    return 15*c-3-large, 15*c-3-small


def bracket(alpha):
    lo, hi = DIGITS//6, 3*DIGITS//8
    while hi-lo > 1:
        mid = (lo+hi)//2
        left, right = bounds(alpha, F(mid, DIGITS))
        if right < 0:
            lo = mid
        else:
            assert left > 0
            hi = mid
    assert bounds(alpha, F(lo, DIGITS))[1] < 0
    assert bounds(alpha, F(hi, DIGITS))[0] > 0
    return lo


def main():
    count = 0
    hits = [0, 0, 0]
    # r=32/41 makes p/q=3/5 at a single transition.
    for length, r in product(range(5), (F(0), F(1, 10), F(1, 3), F(32, 41), F(1))):
        n, local = check_histories(length, r, 4)
        count += n
        hits = [a+b for a, b in zip(hits, local)]
    assert min(hits) > 0
    results = {alpha: bracket(alpha) for alpha in (0, 1, 5, 10, 13)}
    assert all(x > y for x, y in zip(list(results.values()), list(results.values())[1:]))
    assert bounds(20, F(1, 5)) == (0, 0)
    print(json.dumps(dict(transcripts=count, empty_pair_below_tied_above=hits,
                          denominator=DIGITS, strict_lower_numerators=results,
                          at_alpha_20="1/5"), indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()

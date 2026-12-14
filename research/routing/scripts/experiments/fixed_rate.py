"""Exact interval certificates for fixed persistence and a delivery floor.

No approximation is used. The queue oracle learns a redraw flag only
after the entire corresponding traffic epoch. For each coefficient we
minimize over the complete three-slot tree of possible queue observations.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json

from efficiency_epochs import B, M, W, STATES, epoch

# Each tag is unknown (0), tested live (1), or full (2). The first tag
# refers to the installed lane. The other two are in increasing order.
TAGS = tuple((i, j, k) for i, j, k in product(range(3), repeat=3) if j <= k)
INDEX = {s: n for n, s in enumerate(TAGS)}

# Each entry consists of U, price premium delta, common scale L, LA and LB.
# The range is 0 <= U*r <= 1. The scaled potential is (1-U*r)LA+U*r*LB.
CERTIFICATES = (
    (1, F(0), 16,
     (0, 0, 96, 0, 76, 152, 0, 0, 76, 0, 66, 156, 96, 76, 152, 66, 156, 132),
     (0, 0, 16, 0, 0, 42, 0, 0, 16, 0, 0, 43, 16, 0, 43, 0, 27, 67)),
    (1, F(59, 2378), 14268,
     (0, 0, 86670, 0, 67771, 138374, 0, 0, 67771, 0, 57943, 139819,
      86670, 67771, 138374, 57943, 139819, 155043),
     (0, 0, 14622, 0, 0, 39346, 0, 0, 14622, 0, 14622, 39346,
      14622, 0, 39346, 0, 24724, 70770)),
    (2, F(211, 825), 1650,
     (0, 0, 11166, 0, 7200, 17776, 0, 0, 7200, 0, 7022, 15915,
      11166, 7200, 17776, 7022, 15915, 27081),
     (0, 0, 6619, 0, 4787, 10985, 0, 0, 5703, 0, 3883, 11286,
      6619, 4787, 10985, 2848, 10250, 17461)))


def tags(q, live, old):
    assert not q & live

    def tag(b):
        return 2 if b & q else int(bool(b & live))

    return tag(old), *sorted(tag(b) for b in B if b != old)


def prior(s):
    """Rows are (mask, live bits, copy mass, redraw mass)."""
    q = sum(b for b, v in zip(B, s) if v == 2)
    live = sum(b for b, v in zip(B, s) if v == 1)
    assert s == tags(q, live, 1)
    compatible = [x for x in M if not x & q and x & live == live]
    mass = sum(W[x] for x in compatible)
    worlds = ([(x, live, 32*W[x], 0) for x in compatible] +
              [(x, 0, 0, mass*W[x]) for x in M])
    assert sum(row[2] for row in worlds) == sum(row[3] for row in worlds) == 32*mass
    return q, worlds, 32*mass


def certificate(U, delta, L, A, Z):
    """Return coefficient minima, with weights (1-x)^2, x(1-x), x^2.

    Here x=U*r. We multiply the middle coefficient by U and the last
    by U^2. Integer costs use scale L. Z is the right endpoint B.
    """
    premium = int(L*delta)
    assert L*delta == premium and premium % 2 == 0
    offset = 3*premium//2
    assert len(A) == len(Z) == len(TAGS) == 18 and A[0] == Z[0] == 0

    def tree(remaining, q, old, worlds):
        if remaining == 0:
            a = b = c = 0
            for _, live, wc, wr in worlds:
                i = INDEX[tags(q, live, old)]
                a += wc*A[i]
                b += wc*(U*Z[i]+(U-1)*A[i]+offset) + wr*A[i]
                c += ((U-1)*wc+wr)*(U*Z[i]+offset)
            return a, b, c
        candidates = []
        for j in B:
            tested = q | (j if j == old else 0)
            y = int(j == old and not q & j)
            jcost = int(j == old and bool(q & j))
            parts = defaultdict(list)
            a = b = c = 0
            for mask, live, wc, wr in worlds:
                after = tested & ~mask
                charge = L*(jcost+after.bit_count()-y)-premium*y
                b += wc*charge
                c += ((U-1)*wc+wr)*charge
                parts[after].append((mask, live | (tested & mask), wc, wr))
            for after, branch in parts.items():
                u, v, w = tree(remaining-1, after, j, branch)
                a += u
                b += v
                c += w
            candidates.append((a, b, c))
        # Take the three minima independently. Each applies to every tree.
        return tuple(map(min, zip(*candidates)))

    margins = []
    for i, s in enumerate(TAGS):
        q, worlds, D = prior(s)
        a, b, c = tree(3, q, 1, worlds)
        row = (a-D*A[i], b-D*U*(A[i]+Z[i]), c-D*U*U*Z[i])
        assert min(row) >= 0, (s, row)
        margins.append(row)
    return dict(min_copy=str(1-F(1, U)), delta=str(delta),
                potential_max=str(F(max(A+Z), L)),
                zero_counts=[col.count(0) for col in zip(*margins)],
                margins=margins)


def held_check():
    """Mixed coefficient in the physical three-slot held inequality."""
    checks = 0
    for q, i, z in STATES:
        for j in B:
            old = q.bit_count()
            shift = cost = 0
            for x in M:
                dest, (_, _, _, y, t) = epoch(q, i, x, j)
                diff = dest[0].bit_count()-old
                shift += W[x]*diff
                cost += W[x]*(t-3*y)
                if z == x:
                    copy = t-3*y
                    growth = diff
            assert growth >= 0
            assert 32*(copy+2*growth)+6*shift >= 64*(z == 0)
            assert cost+2*shift >= 16
            checks += 1
    assert checks == 243
    return checks


def one_lane():
    """From either boundary state, A attempts service on all three slots."""
    checks = 0
    for q, old in ((0, 1), (1, 2), (1, 4)):
        for x in M:
            busy, installed = q, old
            for n in range(3):
                j = 1 if not n or not busy else (2 if n == 1 else 4)
                assert j != installed or not busy
                busy |= j if j == installed else 0
                assert busy == 1
                busy &= ~x
                installed = j
            assert (busy, installed) in ((0, 1), (1, 4))
            checks += 1
    return checks


def high_floor(rho, r):
    """Largest allowed redraw rate. Check the monotone gap at that endpoint."""
    lower = 3+F(211, 825)*(1-1/(2*rho))
    p = 1-r
    d2 = (1+15*(1-p**2))/32
    d3 = (1+15*(1-p**3))/32
    change = 15*r/32
    y = 3*(1-d3)-change-r*d2/2
    t = 3+3*F(31, 32)-change+y
    assert (y-3*rho)*4000 > F(15, 32)
    assert (3+19*r)*4000 + 22 < 4000*96*(1-rho)
    assert (lower*y-t)*4000 > F(9027, 550) + (lower-2)*F(15, 32)
    return dict(floor=str(rho), min_copy=str(p), held_rate_lower=str(y/3),
                held_cost_upper=str(t/y), queue_cost_lower=str(lower),
                margin_per_epoch=str(lower*y-t))


def main():
    return dict(status='pass', states=[''.join(map(str, s)) for s in TAGS],
                held_rows=held_check(), single_lane=one_lane(),
                certificates=[certificate(*data) for data in CERTIFICATES],
                high=[high_floor(F(3, 4), F(1, 64)), high_floor(F(9, 10), F(1, 40))])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print(json.dumps(main(), sort_keys=True, indent=2))

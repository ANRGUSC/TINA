"""Replay the search rows and enclose the limiting optimal queue prices."""
from fractions import Fraction as F
from itertools import permutations
import argparse
import json

from price_cross import (a, q, b, b0, bmax, TAU, integral, held,
                         hmax, r0, r1, critical)

W = (1, 5, 5, 5, 5, 5, 5, 1)
B = (1, 2, 4)
M = ((16, 10, 5, 1), (6, 20, 5, 1), (1, 15, 15, 1), (1, 15, 15, 1))


def settle(full, old, order, live):
    """Physical slots. Move tested lanes first even during a change."""
    for slot in range(10):
        if full == 7:
            command = next(k for k in order if k != old)
        elif full & old:
            command = next(k for k in order if not full & k)
        else:
            command = old
        admitted = command == old
        if admitted:
            assert not full & old
            full |= old
        order = tuple(sorted(order, key=lambda k: not k & full))
        full &= ~live
        old = command
        if slot >= 6:
            assert admitted == bool(live)
            assert not live or live & old
            assert live or full == 7
    return full.bit_count()


def transition_checks():
    count = 0
    for full in range(8):
        for old in B:
            if full & old and full != 7:
                continue
            for order in permutations(B):
                row = [0]*4
                for mask, w in enumerate(W):
                    row[settle(full, old, order, mask)] += w
                    count += 1
                assert tuple(row) == M[full.bit_count()]
    return count


def moments():
    # Derivatives at zero of m exp(t(M-I)) k. The 4x4 matrix
    # polynomial below annihilates the difference of moments.
    def gen(v):
        return tuple(sum(x*y for x, y in zip(row, v))/32-z for row, z in zip(M, v))
    def mean(v):
        return sum(x*y for x, y in zip(M[0], v))/32
    v = tuple(map(F, range(4)))
    e = tuple(map(F, (1, 1, 1, 0)))
    assert mean(e) == q and gen(e) == tuple(q-x for x in e)
    assert sum(M[0]) == 32
    for i in range(10):
        rhs = (b0 if not i else -r0*(-a)**i-i*r1*(-a)**(i-1))
        assert mean(v) == q*rhs
        v = gen(v)
    # Exact annihilator x (x+1) (x+a)^2. Together with the initial
    # moments this identifies every coefficient of the power series.
    for j in range(4):
        v = tuple(F(j == i) for i in range(4))
        for h in (0, 1, a, a):
            v = tuple(x+h*y for x, y in zip(gen(v), v))
        assert not any(v)
    assert bmax == F(4233, 3751) and b(TAU[0])[1] < 1 < b(TAU[1])[0]


def band(x, y, places=10):
    scale = 10**places
    def fixed(n):
        return f'{n//scale}.{n%scale:0{places}}'
    return [fixed(x*scale//1), fixed(-(-y*scale//1))]


def evaluate(c, rho):
    """Rational bounds including when a schedule breakpoint is close."""
    if c < 0 or not 0 < rho <= q:
        raise ValueError('Expect c >= 0 and 0 < floor <= 31/32')
    if c == 0:
        return dict(queue=band(2+b0, 2+b0), held=band(F(64, 31), F(64, 31)),
                    search=band(rho/q, rho/q))
    lo = max(F(0), (rho-F(1, 2))/(q-F(1, 2)))
    hi = rho/q
    s, t = (max(lo, min(hi, tau/c)) for tau in TAU)
    p1 = 3+q/rho*(integral(c*s)[0]/c-t)
    p2 = 3+q/rho*(integral(c*t)[1]/c-s)
    h, H = held(c)[0]
    return dict(queue=band(p1, p2), held=band(2+h, 2+H), search=band(s, t))


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--scale', type=F, help='c = epochs times redraw probability')
    parser.add_argument('--floor', type=F, default=F(1, 2))
    args = parser.parse_args()
    if args.scale is not None:
        if not 0 < args.floor < q:
            parser.error('use an interior delivery fraction, 0 < floor < 31/32')
        return evaluate(args.scale, args.floor)
    moments()
    checks = transition_checks()
    lam = (31*bmax-16)/15
    assert lam == F(2297, 1815)
    assert 1+(lam-1)*(1-1/(2*critical)) == hmax
    examples = []
    for c in map(F, ('0', '1/8', '1', '5', '65', '100')):
        for rho in map(F, ('1/2', '3/4', '9/10')):
            obj = evaluate(c, rho)
            l, u = map(F, obj['queue'])
            L, U = map(F, obj['held'])
            assert u-l <= F(2, 10**10) and U-L <= F(2, 10**10)
            assert (u < L if rho == F(1, 2) and c >= 65 else l > U)
            examples.append(dict(c=str(c), floor=str(rho), **obj))
    return dict(status='pass', redraw_replays=checks, rows=M, critical=str(critical),
                marginal_price=str(lam), values=examples)


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))

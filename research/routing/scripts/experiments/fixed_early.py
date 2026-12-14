"""Uniform low-persistence comparison, without sampling between the knots.

The queue policy switches on an all-full observation. Its competitor may
see the entire past through the end of the preceding epoch. Interpolate
both the score weights and the potentials to certify each closed interval.
"""
from functools import cache
from itertools import product
import json

from efficiency_epochs import B, M, W, INDEX, STATES, epoch

# p in thousandths and supporting ratio in ten-thousandths.
KNOTS = ((0, 35000), (125, 34750), (250, 34500), (375, 33800), (500, 33200),
         (625, 32500), (700, 32150), (750, 31950), (800, 31700), (850, 31498))
N = 128
D = 32000
DEN = 1000*10000*D**(N+1)


@cache
def switched(q, old, mask):
    """Return relabeled state, admissions and prepaid attempts. No rejections."""
    order = B
    y = failures = 0
    for _ in range(3):
        if not q & old:
            j = old
        elif q == 7:
            j = next(b for b in order if b != old)
        else:
            j = next(b for b in order if not b & q)
        if j == old:
            assert not q & old
            q |= j
            y += 1
        order = tuple(sorted(order, key=lambda b: not q & b))
        q &= ~mask
        failures += q.bit_count()
        old = j

    def rank(x):
        return sum(1 << k for k, b in enumerate(order) if b & x)

    return (rank(q), rank(old), rank(mask)), y, 2*y+failures


def deliveries():
    """Check the potential 'installed exit blocked' for copies and redraws."""
    def charge(dest, y, t):
        _, lane, mask = dest
        assert t >= 2*y
        return 3-y+int(not lane & mask)

    for q, i in product(M, B):
        fresh = 0
        for x in M:
            row = switched(q, i, x)
            fresh += W[x]*charge(*row)
            z, j, m = row[0]
            bad = int(not j & m)
            assert int(bool(z & j)) <= bad
            assert charge(*switched(z, j, m)) <= bad+3*(m == 0)
        assert fresh <= 22+32*int(bool(q & i))
    return 24*8


@cache
def transitions(local):
    rows = []
    for q, i, z in STATES:
        choices = []
        for j in ((None,) if local else B):
            row = []
            for m in M:
                if local:
                    dest, y, t = switched(q, i, m)
                else:
                    dest, (_, _, _, y, t) = epoch(q, i, m, j)
                row.append((INDEX[dest], y, t))
            choices.append((z, row))
        rows.append(choices)
    return rows


def step(local, p, a, val, scale):
    sign = -1 if local else 1
    ret = []
    for row in transitions(local):
        out = []
        for z, terms in row:
            costs = [sign*(10000*t-a*y)*scale+val[j] for j, y, t in terms]
            out.append((1000-p)*sum(w*c for w, c in zip(W, costs))+32*p*costs[z])
        ret.append(min(out))
    return ret


@cache
def potential(local, p, a):
    scale = 1
    v = [0]*len(STATES)
    for _ in range(N):
        v = step(local, p, a, v, scale)
        scale *= D
    return v


def residual(local, point, transition_point):
    """Use a score and potential from one knot with the other's mask kernel."""
    p, a = point
    v = potential(local, p, a)
    row = step(local, transition_point[0], a, v, D**N)
    return [(1000-p)*(x-D*u) for x, u in zip(row, v)]


def compare(local, left, right):
    first = min(residual(local, left, left))
    last = min(residual(local, right, right))
    middle = min(x+y for x, y in zip(residual(local, left, right),
                                      residual(local, right, left)))
    # All integer numerators share denominator DEN. Double the endpoint
    # coefficients to use the weights (1-x)^2, 2x(1-x), x^2.
    gain = min(2*first, middle, 2*last)
    assert gain*6000 > 2*DEN
    span = 0
    for p, a in (left, right):
        v = potential(local, p, a)
        span = max(span, (1000-p)*D*(max(v)-min(v)))
    assert span < 19*DEN
    enough = (2*span)//gain + 1
    assert enough*gain > 2*span
    return dict(epochs=enough, gain_millionths=(gain*10**6)//(2*DEN),
                span_thousandths=(span*1000+DEN-1)//DEN)


def checks():
    tests = deliveries()
    intervals = []
    for left, right in zip(KNOTS, KNOTS[1:]):
        held = compare(False, left, right)
        queue = compare(True, left, right)
        n = max(held['epochs'], queue['epochs'])
        assert (11*(1000-right[0])-1000)*n > 19*right[0]
        intervals.append(dict(copy_thousandths=[left[0], right[0]], held=held,
                              queue=queue, sufficient=n))
    thresholds = [r['sufficient'] for r in intervals]
    assert max(thresholds[:-1]) <= 2000 and max(thresholds) <= 106000
    return dict(status='pass', states=len(STATES), backups=N, packet_rows=tests,
                knots=KNOTS, intervals=intervals)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print(json.dumps(checks(), sort_keys=True, indent=2))

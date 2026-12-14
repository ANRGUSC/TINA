"""Exact supports and independent stationary replay with free in-place idling."""
from fractions import Fraction as F
from itertools import product
import json

WEIGHTS = (1, 5, 5, 5, 5, 5, 5, 1)
LANES = (1, 2, 4)
PRICES = (F(1), F(7251, 7135), F(15, 11), F(285, 121))
ROWS = ((16, 10, 5, 1), (6, 20, 5, 1), (1, 15, 15, 1))
MODES = ((1, 2), (2,), ())


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def certificate(price):
    # Solve the two minima in increasing order of resident count.
    a = min(F(5, 11), price/3)
    x = 1+a
    d1 = 10*x/32
    z0 = 1+d1-a
    b = min((5*x+10*z0)/22, price/3)
    z = z0+b
    d2 = (5*x+10*z)/32
    assert a == min(d1, price/3) and b == min(d2, price/3)
    w = 1+price+d2-b if price != 1 else F(13, 6)
    v = (F(0), x, x+z, x+z+w)
    m = tuple(dot(row, v)/32 for row in ROWS)
    assert m[1]-m[0] == d1 and m[2]-m[1] == d2
    u = (m[0], (10*v[1]+5*v[2]+v[3])/16, (5*v[2]+v[3])/6, v[3])
    h = m[0]-price
    # Each residual is score plus fresh change in continuation minus h.
    full = [k-price+m[k]-v[k]-h for k in range(3)]
    idle = [k-2*price/3+m[max(k-1, 0)]-v[k]-h for k in range(3)]
    wait = [k+m[max(k-1, 0)]-u[k]-h for k in range(4)]
    assert min(x, z, w) >= 0 and min(full+idle+wait) >= 0
    assert all(min(s, t) == 0 for s, t in zip(full, idle, strict=True))
    return dict(price=price, h=h, gaps=(x, z, w), full=full, idle=idle, wait=wait)


def first(bits):
    return bits & -bits


def slot(state, mask, phase, skip):
    q, old, target = state
    if not target:
        assert q == 7
        action, add = old, 0
    elif target != old:
        action, add = target, 0
    elif phase == 0 and q.bit_count() in skip:
        action, add = old, 0
    else:
        action, add = old, old
    assert not add & q
    tried = q | add
    worked = tried & mask
    q = tried & ~mask
    target = first(worked) or (target & ~q) or first(7 ^ q)
    return (q, action, target), bool(add), q.bit_count(), bool(worked)


def settle(state, mask, skip):
    seen = False
    for t in range(15):
        q, old, target = state
        done = (q == 7 and not mask) or (target == old and bool(target & mask)
                                        and not q & mask)
        if done and t % 3 == 0 and t:
            break
        nxt, _, _, success = slot(state, mask, t % 3, skip)
        if seen:
            assert nxt[0] == q
        seen |= success
        state = nxt
    else:
        raise AssertionError("Settlement took more than twelve slots")
    k = q.bit_count()
    for phase in range(3):
        nxt, admitted, failed, _ = slot(state, mask, phase, skip)
        assert nxt == state and failed == k
        assert admitted == (k < 3 and not (phase == 0 and k in skip))
    return k


def transition(skip):
    # Enumerate every incoming configuration, including interrupted searches.
    checks = 0
    for q, old, target, mask in product(range(8), LANES, (0,)+LANES, range(8)):
        if q & target or (q == 7) != (target == 0):
            continue
        nxt = settle((q, old, target), mask, skip)
        if target == old or q == 7:
            assert (nxt == 3) == (mask == 0)
        checks += 1
    rows = []
    for k in range(4):
        q = (1 << k) - 1
        target = first(7 ^ q)
        counts = [0]*4
        for mask, weight in enumerate(WEIGHTS):
            counts[settle((q, target or 1, target), mask, skip)] += weight
        assert tuple(counts) == ROWS[min(k-(k in skip), 2)]
        rows.append(counts)
    return rows, checks


def stationary(rows):
    # pi times the redraw transition equals pi. Scale each row by 32.
    a = [[F(rows[j][i] - 32*(i == j)) for j in range(4)] + [F(0)]
         for i in range(3)] + [[F(1)]*5]
    for j in range(4):
        i = next(i for i in range(j, 4) if a[i][j])
        a[i], a[j] = a[j], a[i]
        a[j] = [e/a[j][j] for e in a[j]]
        for i in range(4):
            if i != j:
                a[i] = [x-a[i][j]*y for x, y in zip(a[i], a[j], strict=True)]
    pi = [row[-1] for row in a]
    assert min(pi) > 0 and sum(pi) == 1
    assert all(dot(pi, col) == 32*p for col, p in zip(zip(*rows), pi, strict=True))
    return pi


def main():
    lines = list(map(certificate, PRICES))
    points = [(F(0), F(0)), (F(1, 2), F(1, 2))]
    searches = []
    for j, skip in enumerate(MODES):
        rows, checks = transition(skip)
        pi = stationary(rows)
        y = sum(pi[k]*(3-(k in skip))/3 for k in range(3))
        f = dot(pi, range(4))
        points.append((y, f))
        searches.append(dict(skip=skip, pi=pi, y=y, f=f, replay_checks=checks))
        for line in lines[j+1:j+3]:
            assert line['wait'][3] == 0
            assert all(line['idle' if k in skip else 'full'][k] == 0 for k in range(3))
    for line, left, right in zip(lines, points[:-1], points[1:], strict=True):
        price, h = line['price'], line['h']
        assert left[0] < right[0] and (right[1]-left[1])/(right[0]-left[0]) == price
        assert left[1]-price*left[0] == right[1]-price*right[0] == h
        assert all(f >= h+price*y for y, f in points)
    held = F(38999, 12896)
    cross = -lines[2]['h']/(2+lines[2]['price']-held)
    assert points[2][0] < cross < points[3][0] and cross == F(80197, 96326)
    assert points[-1] == (F(31, 32), F(4233, 3872))
    floor = F(3, 4)
    weight = (floor-points[1][0])/(points[2][0]-points[1][0])
    pooled = 2 + (weight*points[2][1]+(1-weight)*points[1][1])/floor
    no_idle = 3 + (F(2297, 1815)-1)*(1-1/(2*floor))
    assert weight == F(6144, 7135) and pooled == F(64331, 21405)
    assert no_idle == F(16817, 5445) and pooled < held < no_idle
    return dict(points=points, supports=lines, searches=searches, held_crossing=cross,
                three_quarters=dict(weight=weight, pooled=pooled, no_idle=no_idle))


if __name__ == '__main__':
    print(json.dumps(main(), default=str, indent=2))

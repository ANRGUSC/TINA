"""Limiting queue-only price on every graph with one spare relay.

Use --sources m for the complete m-by-(m+1) graph, or pass adjacency
bit masks with --graph, one integer per source. The floor is total mean
deliveries per slot, not a per-source fraction. The output includes a
single initial coin between executable threshold schedules. Only the
interior of the limiting capacity interval guarantees finite feasibility.
"""
import argparse
from fractions import Fraction as F
from itertools import product
from math import comb
import json


def graph_parameters(rows):
    """Return circuit rank and number of individually unconstrained labels."""
    if not rows or min(rows) < 0:
        raise ValueError('use nonnegative relay bit masks')
    labels = 0
    for row in rows:
        labels |= row
    def rank(mask):
        assignment = {}
        def augment(bit, seen):
            for i, row in enumerate(rows):
                if row & bit and i not in seen:
                    seen.add(i)
                    if i not in assignment or augment(assignment[i], seen):
                        assignment[i] = bit
                        return True
            return False
        while mask:
            augment(mask & -mask, set())
            mask &= mask-1
        return len(assignment)
    n = rank(labels)
    if not n or labels.bit_count() != n+1:
        raise ValueError('need one more usable relay than maximum matching size')
    free = labels
    circuit = sum(rank(free ^ (1 << i)) == n for i in range(free.bit_length()) if free >> i & 1)
    return circuit-1, n+1-circuit


def experiment(m, s, monitors):
    """Group auxiliary masks by live count. mu is for ONE concrete mask."""
    s, q = F(s), 1-F(s)
    if m < 1 or not 0 < s < 1 or monitors < 0:
        raise ValueError('need m >= 1, 0 < live < 1 and monitors >= 0')
    # Initialize rationals explicitly even at deterministic endpoints.
    p = [comb(m, i)*q**i*s**(m-i) for i in range(m+1)]
    g, h = q**(m+1), s**(m+1)
    modes = []
    for live in range(monitors+1):
        mu = s**live*q**(monitors-live)
        mass = mu*comb(monitors, live)
        c, beta = [F(1)], [F(0)]
        for i in range(1, m+1):
            a = s*p[i]/comb(m, i)
            v = q*p[i-1]/comb(m, i)
            assert a+v+g+h <= 1
            c.append(1/(1-mu*a))
            beta.append(mu*v*c[i])
        modes.append((mass, c, beta))
    assert sum(z[0] for z in modes) == 1
    return p, g, h, modes


def opening(m, s, monitors, cut):
    """Solve the stationary redraw frequency for one deterministic schedule."""
    p, g, h, modes = experiment(m, s, monitors)
    slopes, constants = [], []
    for k, (mass, c, beta) in zip(cut, modes, strict=True):
        a, z = [F(1)], [F(0)]
        for i in range(1, m+1):
            a.append(F(0) if i <= k else c[i]+beta[i]*a[-1])
            z.append(F(1) if i <= k else beta[i]*z[-1])
        slopes.append(a)
        constants.append(z)
    def mean(vectors):
        return sum(row[-1]*mode[0] for row, mode in zip(vectors, modes))
    assert g*mean(slopes) < 1
    tau = g*mean(constants)/(1-g*mean(slopes))
    x = F(0)
    for a, z, (mass, c, beta) in zip(slopes, constants, modes):
        t = [l*tau+k for l, k in zip(a, z)]
        assert all(0 <= v <= 1 for v in t)
        assert all(t[i] >= c[i]*tau+beta[i]*t[i-1] for i in range(1, m+1))
        x += mass*sum(l*k for l, k in zip(p, t))
    return tau, x


def thresholds(m, s, monitors):
    """Descending marginal returns. At most m*(monitors+1) changes."""
    p, _, _, modes = experiment(m, s, monitors)
    changes = {}
    for l, (_, _, beta) in enumerate(modes):
        gain, weight = F(0), F(1)
        for i in range(m, 0, -1):
            gain += p[i]/weight
            changes.setdefault(gain, []).append((l, i))
            weight *= beta[i]
    cut = [0]*len(modes)
    for gain in sorted(changes, reverse=True):
        for l, i in changes[gain]:
            assert cut[l]+1 == i
            cut[l] = i
        yield tuple(cut)


def curve(m, s, b, monitors=0):
    """Vertices on the nontrivial interval. Include base and capacity."""
    if b < 2:
        raise ValueError('need at least two slots')
    s, q = F(s), 1-F(s)
    p, g, h, _ = experiment(m, s, monitors)
    n = m+monitors
    ans = []
    def add(rule, x, omitted):
        y = s*(n+x)-omitted
        t = 2*y+q*(n+x)
        ans.append(dict(schedule=rule, y=y, t=t, price=t/y))
    add('fixed', F(0), F(0))
    K = (b-1)*h-1
    if K > 0:
        for cut in thresholds(m, s, monitors):
            tau, x = opening(m, s, monitors, cut)
            add(cut, x, (x+K*tau)/b)
    w = (1-p[0])/(1-q*p[0])
    add('search', 1-p[0]+p[0]*w, h*w)
    assert ans[-1]['y'] == s*(n+1)-h
    slopes = []
    for left, right in zip(ans, ans[1:]):
        assert right['y'] > left['y']
        slopes.append((right['t']-left['t'])/(right['y']-left['y']))
    assert all(l < k for l, k in zip(slopes, slopes[1:]))
    return ans


def at_floor(vertices, floor):
    y = F(floor)
    if y <= 0:
        raise ValueError('positive total floor required')
    if y <= vertices[0]['y']:
        return dict(price=vertices[0]['price'], schedules=[('fixed', F(1))])
    for l, r in zip(vertices, vertices[1:]):
        if y <= r['y']:
            wt = (y-l['y'])/(r['y']-l['y'])
            t = (1-wt)*l['t']+wt*r['t']
            return dict(price=t/y, schedules=[(p['schedule'], f)
                        for p, f in ((l, 1-wt), (r, wt)) if f])
    return None


def check():
    assert graph_parameters((3, 6)) == (2, 0)
    assert graph_parameters((3, 4)) == graph_parameters((7, 4)) == (1, 1)
    fair, floor = F(1, 2), F(5, 4)
    small = curve(2, fair, 9)
    large = curve(2, fair, 10)
    assert at_floor(small, floor)['price'] == F(107, 35)
    assert at_floor(large, floor) == dict(price=F(1083, 355),
        schedules=[((1,), F(117, 142)), ((2,), F(25, 142))])
    assert [(p['y'], p['t']-2*p['y']) for p in large] == [
        (F(1), F(1)), (F(475, 384), F(83, 64)), (F(839, 640), F(89, 64)), (F(11, 8), F(83, 56))]
    n = 0
    for m, l, s in product(range(1, 7), range(4), map(F, ('1/7','1/3','1/2','2/3','5/6','99/100'))):
        root = 1+s**(-m-1)
        lo = int(root)
        for b in (lo, lo+1, 2*lo+1):
            pts = curve(m, s, b, l)
            assert (len(pts) == 2) == (b <= root)
            if b > root:
                y = (pts[0]['y']+pts[-1]['y'])/2
                assert at_floor(pts, y)['price'] < at_floor([pts[0], pts[-1]], y)['price']
            n += 1
    return dict(status='pass', parameter_cases=n, ten=large, nine=small,
                biased=curve(2,F(2, 3),8,2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument('--sources', type=int)
    group.add_argument('--graph', type=int, nargs='+', help='adjacency bit masks, one per source')
    cli.add_argument('--live', type=F, default=F(1, 2))
    cli.add_argument('--slots', type=int, default=10)
    cli.add_argument('--floor', type=F, default=F(5, 4))
    args = cli.parse_args()
    if args.sources is None and args.graph is None:
        value = check()
    else:
        m, l = graph_parameters(args.graph) if args.graph else (args.sources, 0)
        pts = curve(m, args.live, args.slots, l)
        value = dict(circuit=m+1, monitors=l, vertices=pts,
                     floor=args.floor, limiting=at_floor(pts, args.floor))
    print(json.dumps(value, default=str, sort_keys=True, indent=2))

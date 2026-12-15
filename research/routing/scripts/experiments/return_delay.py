"""Enclose the age for a strict simultaneous rate and price win.

Example: python scripts/experiments/return_delay.py --graph 3 12 21 --slots 18
Requires an exact queue frontier. The floor guarantee uses theta = 1.
"""

import argparse
from fractions import Fraction as Q
import json

from multi_cross import exp_bounds, survival
from return_frontier import Graph, interpolate, validate


def held_prices(a, s):
    """Rational lower and upper bounds for the attainable low-demand price."""
    assert 0 <= a <= 1 and 0 < s < 1
    q, t = 1-s, 1-2*s
    if t == 0:
        integral = (a, a)
    else:
        power = exp_bounds(t*a) if t > 0 else survival(-t*a)
        integral = sorted((e-1)/t for e in power)
    # z/(s+qz) = 1/(s exp(a)+q). Both e and the integral raise the price.
    return tuple(2/s - q/s*max(0, 1-q*(e-1+i)/2)/(s*e+q)
                 for e, i in zip(exp_bounds(a), integral))


def crossing(graph, b, s=Q(1, 2)):
    problem = Graph(graph, b, s)
    cert = problem.report()
    checked = validate(json.loads(json.dumps(cert, default=str)))
    assert checked['status'] == 'pass'
    cap, rank = cert['capacity'], max(a.bit_count() for a in problem.menu)
    d = cap-s*rank
    if not d:
        return dict(graph=graph, rank=rank, capacity=cap, status='equal capacities')
    assert d > 0

    def quote(z):
        return interpolate(cert['vertices'], cert['edges'], s*rank+d*z)

    def side(n):
        a = Q(n, 10**12)
        lower, upper = held_prices(a, s)
        left, right = survival(a)
        if upper < quote(left)['price']:
            return -1
        if lower > quote(right)['price']:
            return 1
        return 0

    lo, hi = 0, 10**12
    assert side(lo) == -1 and side(hi) == 1
    while hi-lo > 1:
        n = (lo+hi)//2
        sign = side(n)
        if not sign:
            # Do not assign a sign inside the Taylor remainder.
            lo, hi = n-1, n+1
            break
        if sign < 0:
            lo = n
        else:
            hi = n
    if not (side(lo) == -1 and side(hi) == 1):
        raise ArithmeticError('unresolved near a grid boundary')
    a, u = Q(lo, 10**12), Q(hi, 10**12)
    beta = s+(1-s)*survival(u)[0]
    safe = beta*max(s*rank, cap/(1+(1-s)/s*(1-survival(s*u)[0])))
    floor = Q(int(1000*safe), 1000)
    edges = sorted({quote(survival(a)[1])['left'], quote(survival(u)[0])['left']})
    return dict(graph=graph, slots=b, live=s, rank=rank, capacity=cap, status='pass',
                lower_trillionths=lo, upper_trillionths=hi, eligible_floor=floor,
                edges=[dict(index=i, slope=cert['edges'][i]['slope'],
                            gain=cert['edges'][i]['gain']) for i in edges])


def tests():
    results = []
    for b in [10, 18]:
        small, large = [crossing([3, 12, mask], b) for mask in [5, 21]]
        assert small['upper_trillionths'] < large['lower_trillionths']
        results += [small, large]
    ref = crossing([15, 15], 10)
    assert ref['lower_trillionths'] == 104401845490
    assert crossing([1, 2], 3)['status'] == 'equal capacities'
    for s in (Q(1, 3), Q(4, 5)):
        results.append(crossing([3], 3, s))
    return dict(status='pass', results=results)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--graph', nargs='+', type=int, help='one neighborhood mask per source')
    parser.add_argument('--slots', type=int, default=10)
    parser.add_argument('--live', type=Q, default=Q(1, 2))
    args = parser.parse_args()
    result = crossing(args.graph, args.slots, args.live) if args.graph else tests()
    print(json.dumps(result, default=str, indent=2, sort_keys=True))

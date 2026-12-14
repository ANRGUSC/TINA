"""Optimal pooled attempts per delivery under an expected delivery floor.

Use --epochs 2 --copy 1/2 --floor 1/2. Amounts in the output are
exact fractions. The two endpoint keys are arguments to witness in
held_support.py or queue_support.py. The queue state count can grow
rapidly past five epochs. Held policies use a bounded state space.
"""
import argparse
from fractions import Fraction as F
from functools import cache
import json

import held_support
import queue_support


def optimize(support, E, p, rho):
    """Call an exact support oracle. Floor is a fraction of 3E."""
    p, rho = F(p), F(rho)
    if E <= 0 or not 0 <= p <= 1 or not 0 < rho <= 1:
        raise ValueError('Require E >= 1, 0 <= p <= 1 and 0 < floor <= 1')
    g = 3 * E * rho

    @cache
    def ask(price=None, side='max'):
        y, t = support(E, p, price, side)
        return F(y), F(t)

    # First find an attainable maximum, then the flattest origin ray.
    high = ask()
    data = dict(required=g, max_Y=high[0], T_at_max_Y=high[1],
                feasible=high[0] >= g)
    if high[0] < g:
        return data
    low = high
    while True:
        price = low[1] / low[0]
        point = ask(price, 'max')
        cost = point[1] - price*point[0]
        if cost == 0:
            assert point[0] >= low[0]
            low = point
            break
        assert cost < 0 and point[0] > 0
        low = point

    if low[0] >= g:
        a = b = low
        right = F(1)
    else:
        # A chord gives the next price. If the exposed face misses
        # the target, discard the entire interval on that side.
        while True:
            assert low[0] < g <= high[0]
            price = (high[1]-low[1]) / (high[0]-low[0])
            a, b = ask(price, 'min'), ask(price, 'max')
            if a[0] <= g <= b[0]:
                right = F(1) if a == b else (g-a[0])/(b[0]-a[0])
                break
            if g < a[0]:
                assert a[0] < high[0]
                high = a
            else:
                assert b[0] > low[0]
                low = b
    y, t = ((1-right)*x + right*z for x, z in zip(a, b))
    ratio = t / y
    assert y >= g and price >= ratio and (price-ratio)*(y-g) == 0
    assert 0 <= right <= 1 and a[1]-price*a[0] == b[1]-price*b[0]
    assert t-price*y == (ratio-price)*g
    ends = [dict(price=price, side=side, probability=mass, Y=x, T=z)
            for mass, side, (x, z) in ((1-right, 'min', a), (right, 'max', b))
            if mass > 0]
    assert all(ask(price, e['side']) == (e['Y'], e['T']) for e in ends)
    return dict(**data, Y=y, T=t, ratio=ratio, excess_price=price-ratio,
                programs=ends, support_calls=ask.cache_info().misses)


def comparison(E, p, floor, which='both'):
    row = dict(epochs=E, copy=p, floor=floor)
    for name, module in (('held', held_support), ('queue', queue_support)):
        if which in (name, 'both'):
            row[name] = optimize(module.support, E, p, floor)
    return row


def checks():
    import rate_oracle as oracle
    n = edges = 0
    cases = {'coin': 0, 'infeasible': 0, 'binding': 0, 'slack': 0}
    for E in range(1, 4):
        for c in (F(0), F(1, 8), F(1)):
            p = 1-c/E
            for model, independent in ((held_support, oracle.held),
                                       (queue_support, oracle.queue)):
                h = independent(E, p)
                for v, w in zip(h, h[1:]):
                    price = (w[1]-v[1])/(w[0]-v[0])
                    assert model.support(E, p, price, 'min') == v[:2]
                    assert model.support(E, p, price, 'max') == w[:2]
                    edges += 1
                for g in (F(1, 3), F(3*E, 2), F(9*E, 4), F(27*E, 10), h[-1][0], 3*E):
                    alt = oracle.floor(h, g)
                    result = optimize(model.support, E, p, g/(3*E))
                    n += 1
                    assert result['feasible'] == (alt is not None)
                    if alt is None:
                        cases['infeasible'] += 1
                        continue
                    assert (result['ratio'], result['Y'], result['T']) == alt[:3]
                    cases['coin'] += len(result['programs']) == 2
                    cases['binding' if result['Y'] == g else 'slack'] += 1
    assert all(cases.values())
    a, b = (comparison(2, F(1, 2), f) for f in (F(1, 2), F(2, 3)))
    assert a['queue']['ratio'] < a['held']['ratio']
    assert b['queue']['ratio'] > b['held']['ratio']
    return dict(status='pass', comparisons=n, edges_both_sides=edges,
                events=cases, reversal=[a, b])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--epochs', type=int, help='omit for regression checks')
    parser.add_argument('--copy', type=F, default=F(1, 2))
    parser.add_argument('--floor', type=F, default=F(1, 2))
    parser.add_argument('--policy', choices=('held', 'queue', 'both'), default='both')
    args = parser.parse_args()
    out = (checks() if args.epochs is None else
           comparison(args.epochs, args.copy, args.floor, args.policy))
    print(json.dumps(out, default=str, sort_keys=True, indent=2))

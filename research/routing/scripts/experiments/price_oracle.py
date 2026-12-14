"""Exact tests of a first-slot queue switch and its later retry charge."""
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial
import json


def prices(x, z):
    d = 10*x/32
    e = (5*x+10*z)/32
    b = (23+16*d+6*e)/31
    return d, e, b, max(b, (31*b-16)/15)


def certificates():
    # On each side of b=1 all residuals are affine in (X,Z).
    # Intersect that line with the two sloping edges of the gap triangle.
    vertices = [(F(0), F(0))]
    for slope in (F(1), F(27, 22)):
        d, e, _, _ = prices(F(1), slope)
        kink = 8/(16*d+6*e)
        assert 0 < kink < F(16, 11)
        assert prices(kink, slope*kink)[2] == 1
        vertices.extend((x, slope*x) for x in (kink, F(16, 11)))
    rows = []
    for x, z in vertices:
        d, e, b, price = prices(x, z)
        row = (price-b, 15*price-31*b+16, 5*price-1-6*e,
               2*price-3*d, 2*price-3*e, price + 15*z/32 - 3*d)
        assert min(row) >= 0
        rows.append(row)
    return dict(zip(('start', 'wait_one', 'wait_two', 'double_one',
                     'double_two', 'paired'), map(min, zip(*rows))))


def witness():
    x, z = F(16, 11), F(216, 121)
    d, e, b, price = prices(x, z)
    assert (d, e, b, price) == (F(5, 11), F(95, 121), F(4233, 3751), F(2297, 1815))
    # At t=8, 11t/16 = 11/2. Bound exp(11/2) below by four terms.
    partial = sum(F(11, 2)**k/factorial(k) for k in range(4))
    assert partial > 32
    lower = 3*d*F(31, 32) - price
    assert lower > 0 and price < 3*d < price + 15*z/32
    return dict(terminal_price=price, terminal_saving=3*d,
                single_miss_deficit=3*d-price, t8_deficit_above=lower,
                paired_surplus=price + 15*z/32 - 3*d)


def paired_replays():
    # One common action at a time suffices until the observations separate.
    ports = (1, 2, 4)
    checks = 0
    for i, j, dead in permutations(ports):
        for old, a in product(ports, repeat=2):
            tested = dead | (a if old == a else 0)
            copy = tested & ~(i | j)
            fresh = tested & ~j
            assert copy == dead
            assert fresh == (dead | i if old == a == i else dead)
            checks += 1
    return checks


if __name__ == '__main__':
    print(json.dumps(dict(witness=witness(), residual_minima=certificates(),
                          replay_checks=paired_replays()), indent=2, default=str))

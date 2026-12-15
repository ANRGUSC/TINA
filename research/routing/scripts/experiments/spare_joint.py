"""Enclose the joint threshold and exhibit a strict two-metric certificate.
All signs are rational. The exponent is bounded by Taylor sums with a tail bound.
"""
from fractions import Fraction as F
import json

from held_spare import exp_bounds
from spare_frontier import curve, at_floor


def bounds(a):
    lo, hi = exp_bounds(a)
    return 1/hi, 1/lo


def held(a, z):
    return 3+(3*(1-z)+a*z)/(2*(1+z))


def capacity(z):
    return 1+3*z/8


def queue(y):
    return 3+2*(1-1/y)/7


def signs(a):
    l, u = bounds(a)
    return held(a, u)-queue(capacity(u)), held(a, l)-queue(capacity(l))


def main():
    lo = F(74491875081129205, 10**18)
    hi = lo+F(1, 10**18)
    assert 0 < lo < hi < F(1, 8)
    assert signs(lo)[1] < 0 < signs(hi)[0]
    pts = curve(2, F(1, 2), 3)
    assert at_floor(pts, F(5, 4))['price'] == F(107, 35)
    # A cost-only advantage still fails the joint test at an intermediate age.
    a = F(3, 50)
    l, u = bounds(a)
    assert F(107, 35) < held(a, u) <= held(a, l) < queue(capacity(l))
    # At age 1/10 a fixed coin leaves strict slack on both coordinates.
    a = F(1, 10)
    l, u = bounds(a)
    floor = F(5, 4)
    y = F(27, 20)
    rule = at_floor(pts, y)
    assert rule['price'] == queue(y)
    assert rule['schedules'] == [('fixed', F(1, 15)), ('search', F(14, 15))]
    assert floor < capacity(l) < capacity(u) < y
    assert y-capacity(u) > F(1, 100)
    assert held(a, u)-queue(y) > F(3, 125)
    # Check the two strict tests at rational inputs. H is never rounded.
    checked = 0
    for i in range(1, 406):
        a = F(i, 1000)
        l, u = bounds(a)
        H = capacity(u)
        assert capacity(l) > floor
        if a < lo:
            assert signs(a)[1] < 0
        else:
            eps = held(a, u)-queue(H)
            assert eps > 0
            y0 = H+min((F(11, 8)-H)/2, eps)
            assert H < y0 < F(11, 8)
            assert at_floor(pts, y0)['price'] == queue(y0) < held(a, u)
            assert queue(y0)-queue(H) <= F(2, 7)*eps
        checked += 1
    print(json.dumps(dict(status='pass', joint_root=[lo, hi], checked=checked,
                          at_one_tenth=dict(target=y, rule=rule,
                                          delivery_gap_above='1/100',
                                          price_gap_above='3/125')),
                     default=str, sort_keys=True, indent=2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()

"""Isolate the limiting optimum gap and propagate explicit finite errors."""
from fractions import Fraction as F
import json

import rare_held as held
import rare_local as local


def gap(c, order=18):
    lo, hi = held.limit(c, order)
    a, b = local.limit(c, order)
    return lo-b, hi-a


def isolate(digits=20):
    """Locate one decimal cell by comparing rational Taylor intervals."""
    a, b = 0, 10**digits // 4
    scale = 10**digits
    while b-a > 1:
        m = (a+b)//2
        lo, hi = gap(F(m, scale), max(18, digits))
        if hi < 0:
            a = m
        else:
            assert lo > 0
            b = m
    return F(a, scale), F(b, scale)


def check():
    lower, upper = isolate()
    scale = 10**20
    assert lower*scale == 11517031396631258842 and upper-lower == 1/F(scale)
    negative, positive = gap(lower, 13), gap(upper, 13)
    assert -14 < scale*negative[0] <= scale*negative[1] < -13
    assert 29 < scale*positive[0] <= scale*positive[1] < 30
    q = local.B0 + local.D0*local.A
    h = held.LINEAR + sum(F(32-k, 32)*u*(1-F(32-k, 128) if u > 0 else 1)
                          for k, u in held.TERMS)
    # The queue derivative includes -F0*(1-A*c)*exp(-A*c), nonpositive here.
    slope = h - q
    assert slope > 42
    worst = (48+F(139, 8))/8 + (448+F(672, 40))/64
    assert worst < 42*F(3, 8)
    assert 42*(F(1, 8)-upper) > worst/40
    assert F(1, 20)+39*max(abs(u-F(11517, 100000)) for u in [lower, upper]) < F(3, 8)
    # Is the first-order forecast too high?
    dq = q-local.F0
    dr = held.LINEAR+sum(F(32-k, 32)*u for k, u in held.TERMS)
    linear = F(5)/(dr-dq)
    assert upper < linear == F(80, 693)
    return dict(status="pass", units="32 times held minus local expected losses",
                numerator_floor=int(lower*scale), denominator=scale,
                endpoint_gaps=[[str(v) for v in row] for row in (negative, positive)],
                derivative_lower_bound=str(slope), first_order=str(linear),
                scaled_threshold_error="3/(8E) for E >= 4",
                samples={str(c): list(map(str, gap(c))) for c in
                         [F(0), F(1, 10), F(1, 8), F(1, 4)]})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(json.dumps(check(), indent=2, sort_keys=True))

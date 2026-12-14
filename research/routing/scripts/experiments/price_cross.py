"""Independent rational enclosures for the limiting held and queue price comparison."""
from fractions import Fraction as F
from functools import cache
import json

q, a = F(31, 32), F(11, 16)
b0 = F(23, 31)
# Expand the coefficients of X and Z in the queue formula.
wx, wz = F(16*10 + 6*5, 32*31), F(6*10, 32*31)
r0, r1 = (wx + wz*F(27, 22))/a, wz*F(5, 22)
bmax, beta = b0+r0, r0/a+r1/a**2
# The held formula has these coefficients on the decaying modes of (cH)'.
hmax = (95+F(101, 416))/93
modes = (((90-F(15, 16))/93, F(1, 2)), (-F(20, 13*93), F(13, 16)),
         (F(55, 32*93), F(1)))
alpha = sum(v/t for v, t in modes)
d = q*(bmax-1)/(2*q-1)
critical = d/(2*d+1-hmax)
pole = (alpha-q*beta/critical)*critical**2/d


@cache
def decay(x):
    """Enclose exp(-x) by two adjacent Taylor sums and exact squaring."""
    assert x >= 0
    if x >= 64:
        return F(0), F(1, 2**64)
    n = 1
    while x > 1:
        x /= 2
        n *= 2
    y = term = F(1)
    for j in range(1, 24):
        term *= -x/j
        y += term
    assert 0 <= y <= y-term <= 1
    return y**n, (y-term)**n


def held(c):
    """Return enclosures of H and h = (cH)'."""
    cs = []
    for side in (0, 1):
        H = h = hmax
        for v, t in modes:
            e = decay(t*c)
            H -= v*(1-e[side if v > 0 else 1-side])/(t*c)
            h -= v*e[1-side if v > 0 else side]
        cs.append((H, h))
    return tuple(zip(*cs))


def b(u):
    return tuple(bmax-(r0+r1*u)*e for e in reversed(decay(a*u)))


def integral(u):
    return tuple(bmax*u-beta+(beta+r1*u/a)*e for e in decay(a*u))


TAU = F('1.686727778401888'), F('1.686727778401889')


def queue(c, rho):
    if rho == 0:
        return (b0, b0), 'zero-floor limit'
    upper = c*rho/q
    lower = c*max(0, (rho-F(1, 2))/(q-F(1, 2)))
    if upper <= TAU[0]:
        l = u = upper
        mode = 'wait and search'
    elif lower >= TAU[1]:
        l = u = lower
        mode = 'A and search'
    else:
        assert lower <= TAU[0] < TAU[1] <= upper
        l, u = TAU
        mode = 'middle'
    # I is increasing, hence I(l)-u <= I(t)-t <= I(u)-l.
    factor = q/(rho*c)
    return (1+factor*(integral(l)[0]-u), 1+factor*(integral(u)[1]-l)), mode


def bracket(rho, left, right):
    l, u = F(left), F(right)
    assert 0 <= rho < critical and 0 < l < u
    ql, mode = queue(l, rho)
    qu, end_mode = queue(u, rho)
    assert mode == end_mode
    assert held(l)[0][1] < ql[0]
    assert held(u)[0][0] > qu[1]
    return dict(floor=str(rho), c=[left, right], regime=mode)


def main():
    assert (r0, r1, bmax, beta) == (F(1450, 3751), F(75, 5456),
                                    F(4233, 3751), F(24400, 41261))
    assert hmax-sum(v for v, _ in modes) == F(2, 31)
    assert (hmax, alpha, d) == (F(13207, 12896), F(320785, 167648), F(241, 1815))
    assert critical == F(3107936, 5651407)
    assert F(1, 2) < critical < q and alpha > 2*q*beta
    assert pole == F(697558825810800, 351322411876139)
    assert b(TAU[0])[1] < 1 < b(TAU[1])[0]
    H5, h5 = held(F(5))
    H8, h8 = held(F(8))
    assert H5[1] < F(7, 10) < b0
    assert H8[1] < F(4, 5) < integral(F(1))[0]
    assert b(F(1))[1] < F(94, 100) < h5[0]
    assert 1 < h8[0]
    assert 2*q*beta < F(6, 5) < 5*(h5[0]-H5[1])
    assert alpha < 16*q*(TAU[0]-integral(TAU[1])[1])
    result = [
        bracket(F(0), '6.52071341', '6.52071342'),
        bracket(F(1, 16), '8.57205568', '8.57205569'),
        bracket(F(1, 8), '21.95089359', '21.95089360'),
        bracket(F(1, 2), '64.99554532', '64.99554533'),
        bracket(F(17, 32), '99.90505874', '99.90505875'),
        bracket(F(27, 50), '191.82640352', '191.82640353'),
        bracket(F(549, 1000), '2103.84324', '2103.84325')
    ]
    print(json.dumps(dict(critical=critical, pole=pole, tau=TAU,
                          queue_integral_deficit=beta, held_integral_deficit=alpha,
                          crossings=result), indent=2, sort_keys=True, default=str))


if __name__ == '__main__':
    main()

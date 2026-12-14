"""Two age-one reports and a proportional or missing third report.

All assertions use integers, fractions or outward-rounded integer intervals.
The hidden-path tree checks the auxiliary problem of earning rewards on
vacant fast queues, not the original held problem at finite horizon.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import factorial
import json

WEIGHTS = (1, 5, 5, 5, 5, 5, 5, 1)
MASKS = range(8)
DIGITS = 10**12


def packet(q, installed, action, mask):
    loss = -3 * int(mask == 0)
    for _ in range(3):
        if installed != action or q & action:
            loss += 1
        else:
            q |= action
        q &= ~mask
        installed = action
    return q, loss


def sticky(v, old):
    if v & old:
        return old
    return v & -v if v else 4


def check_base():
    setup = events = 0
    for mask, w in enumerate(WEIGHTS):
        a = sticky(mask & 3, 1)
        q, cost = packet(0, 1, a, mask)
        setup += w * cost
        assert packet(q, a, a, mask) == (q, 0)
    assert setup == 14
    for old, q in product(MASKS, repeat=2):
        v = old & 3
        if old & q or (not v and bool(q & 4) != (old == 0)):
            continue
        for a in (1, 2, 4):
            if a != sticky(v, a):
                continue
            total = carried = 0
            for m, w in enumerate(WEIGHTS):
                q1, x = packet(q, a, a, m)
                b = sticky(m & 3, a)
                q2, y = packet(q1, a, b, m)
                assert packet(q2, b, b, m) == (q2, 0)
                total += w * (x + y)
                carried += w * int(bool(m & 3 and q2 & 4))
                events += 1
            assert total == (43 + bool(q & 4) if v else 55 + 32 * (old == 0))
            assert carried == 15 * (not v or bool(q & 4))
    return events


def ticket_tree(E, d, r):
    """Pool full hidden paths by reporting history. Try every subset."""
    n = d + E - 1
    a, b = r.numerator, r.denominator
    kernel = [[32 * (b-a) * (i == j) + a * w for j, w in enumerate(WEIGHTS)]
              for i in MASKS]
    nodes = defaultdict(lambda: [0, 0, set()])
    for path in product(MASKS, repeat=n):
        mass = WEIGHTS[path[0]]
        for i in range(1, n):
            mass *= kernel[path[i-1]][path[i]]
        if not mass:
            continue
        label = (path[0],) + tuple(m & 3 for m in path[1:d-1])
        parent = ()
        for t in range(E):
            m = path[t+d-1]
            label += ((path[t] & 4) | (m & 3),)
            nodes[parent][2].add(label)
            nodes[label][0] += mass
            nodes[label][1] += mass * (m == 0)
            parent = label

    @cache
    def best(label, tickets, old):
        v = label[-1] & 3
        action = sticky(v, old)
        mass, dead, children = nodes[label]
        scores = []
        for use in range(4):
            if use & ~tickets or (v and use):
                continue
            gain = use.bit_count() * (3 * dead - 2 * mass)
            if use and len(label) > d and children:
                gain -= mass - dead
            for nxt in children:
                u = nxt[-1] & 3
                new = ((tickets & ~use) | (v & ~action)) & ~u
                gain += best(nxt, new, action)
            scores.append(gain)
        return max(scores)

    total = 32 * (32*b)**(n-1)
    assert sum(nodes[z][0] for z in nodes[()][2]) == total
    gain = sum(best(z, 3 & ~z[-1], 1) for z in nodes[()][2])
    return F(gain, total), len(nodes)-1


def tickets(E, d, r):
    n, T = d-1, E-1
    v = r / 32
    q = 1 - 26*v
    b = F(5, 6) * (1 - ((1-r)/q)**n)
    s = max(F(0), 1-3*b)
    P = [F(0)]
    H = {k: [k*s] for k in (1, 2)}
    L = {k: [F(0)] for k in (1, 2)}

    def wait(k, w, t):
        mature = q**w * (H[k][t-w]+5*L[k][t-w])/6 if w <= t else 0
        return mature + 10*k*v * sum(q**i * P[t-i-1] for i in range(min(w, t)))

    for t in range(T):
        P.append((1-22*v)*P[t]+6*v*wait(1, n, t))
        for k in (1, 2):
            H[k].append(max(k*s-b, (1-31*v)*H[k][t]+5*v*L[k][t]+10*k*v*P[t]))
            L[k].append(v*H[k][t]+(1-27*v)*L[k][t]+10*k*v*P[t])
    gain = 20*P[T] + q**n*(2*s+5*L[2][T])
    gain += 156*v*sum(q**i * wait(2, n-i, T) for i in range(n))
    gain += 6*v*sum(10*P[t]+6*wait(1, n, t) for t in range(T))
    return gain/32


# Endpoints are integers in units of 10^-36. Every operation encloses
# its arguments, including signed products and noninteger multipliers.
D = 10**36


def ii(x):
    if isinstance(x, I):
        return x
    if isinstance(x, int):
        return I(x*D, x*D)
    y = D*x
    return I(y.numerator//y.denominator, -(-y.numerator//y.denominator))


class I:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        y = ii(other)
        return I(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-ii(other))

    def __rsub__(self, other):
        return ii(other) + (-self)

    def __mul__(self, other):
        if isinstance(other, int):
            x, y = self.lo*other, self.hi*other
            return I(min(x, y), max(x, y))
        y = ii(other)
        z = (self.lo*y.lo, self.lo*y.hi, self.hi*y.lo, self.hi*y.hi)
        return I(min(z)//D, -(-max(z)//D))

    __rmul__ = __mul__

    def __truediv__(self, j):
        assert isinstance(j, int) and j > 0
        return I(self.lo//j, -(-self.hi//j))

    def norm(self):
        return max(abs(self.lo), abs(self.hi))


def expminus(x):
    x = ii(x)
    assert 0 <= x.lo <= x.hi <= D
    value = ii(1)
    for j in range(28, 0, -1):
        value = 1-x*value/j
    assert 10**29 < factorial(29)
    return value + I(-10**7, 10**7)


def flow(y, dt, rhs):
    """Exact enclosure of exp(dt M)y by Taylor, M the linear rhs."""
    y = tuple(ii(v) for v in y)
    length = len(y)
    dt = ii(dt)
    assert 0 <= dt.lo <= dt.hi <= D and max(a.norm() for a in y) <= 4*D
    columns = [rhs(tuple(ii(int(i == j)) for i in range(length)))
               for j in range(length)]
    assert max(sum(a.norm() for a in row) for row in zip(*columns)) <= 2*D
    term = y
    for j in range(1, 29):
        term = tuple(dt*v/j for v in rhs(term))
        y = tuple(a+b for a, b in zip(y, term))
    # Tail <= 8 * 2^29 / 29! for norm <= 2 and input norm <= 4.
    assert F(8 * 2**29, factorial(29)) < F(1, 10**21)
    return tuple(v+I(-10**15, 10**15) for v in y)


def phase(y, end, u, s, b, k, rhs):
    """Solve across the switch of H_k, splitting time with rational bounds."""
    def delta(t):
        return (k*s*(expminus(26*u*t)+5*expminus(32*u*t))/6 - (k*s-b))

    assert delta(0).lo > 0 and delta(end).hi < 0
    lo, hi = F(0), end
    for _ in range(64):
        mid = (lo+hi)/2
        value = delta(mid)
        if value.hi < 0:
            hi = mid
        else:
            assert value.lo > 0
            lo = mid
    switch = I(ii(lo).lo, ii(hi).hi)
    y = flow(y, switch, lambda z: rhs(z, k*s*(z[1]+5*z[2])/6))
    return flow(y, ii(end)-switch, lambda z: rhs(z, (k*s-b)*z[0]))


def gains32(c, gamma):
    if gamma is None:
        return ii(0)
    u = ii(c)/32
    if gamma == 0:  # limit through strictly positive delays
        def right(z):
            a, l, p, _ = z
            return (ii(0), u*(a-27*l+10*p), u*(a+5*l-22*p), p)
        _, l, p, ip = flow((1, 0, 0, 0), 1, right)
        return 2+10*l+26*p+192*u*ip

    decay = expminus(26*u*gamma)
    b = (1-expminus(6*u*gamma))*5/6
    s = 1-3*b
    assert s.lo > 0

    def first(z, H2):
        _, a, b0, l, _ = z
        return (ii(0), -26*u*a, -32*u*b0, u*(H2-27*l), (H2+5*l)/6)

    assert gamma in (F(1, 2), F(1), F(2))
    t = min(F(1), gamma)
    _, _, _, l2, area = phase((1, 1, 1, 0, 0), t, u, s, b, 2, first)
    if gamma >= 1:
        return decay*(2*s+5*l2+156*u*area)

    # At t=gamma+v, P(v)=0. Feed the first half's H_1(v), L_1(v)
    # into the second half's P(t), its convolution Z(t), and L_2(t).
    def second(z, H1):
        a0, a, b0, l1, p, z0, l2, _, _ = z
        H2 = (2*s-b)*a0
        return (ii(0), -26*u*a, -32*u*b0, u*(H1-27*l1),
                u*(-22*p+decay*(H1+5*l1)+60*u*z0),
                p-26*u*z0, u*(H2-27*l2+20*p), p, (H2+5*l2)/6)

    y = phase((1, 1, 1, 0, 0, 0, l2, 0, 0), t, u, s, b, 1, second)
    _, _, _, _, p, z, l2, ip, area = y
    return (26*p+decay*(2*s+5*l2+156*u*area)+120*u*(z-decay*ip)+192*u*ip)


@cache
def gap_base32(c):
    assert 0 < c <= F(5, 23)
    # Integrate the carried-C recurrence exactly.
    base = (14 + F(185, 4)*c + F(90, 32*17)*c
            - F(90, 17**2)*(1-expminus(F(17, 32)*c)))
    # Recency rows from the common-age calculation.
    matrix = ((16, 10, 5, 1), (6, 20, 5, 1), (1, 15, 15, 1), (1, 15, 15, 1))
    g = (17, 13, 14, 46)
    w = tuple(F(x, 32) for x in matrix[0])
    total = stage = F(17)
    term = F(1)
    for j in range(1, 19):
        stage += sum(x*y for x, y in zip(w, g))
        w = tuple(sum(x*y for x, y in zip(w, col))/32 for col in zip(*matrix))
        term = term*c/j
        total += term*stage
    tail = term*c/19 * (17+46*19)/(1-c/19)
    queue = expminus(c)*(ii(total)+I(0, ii(tail).hi))
    return base - queue


def bracket(gamma):
    def gap(n):
        c = F(n, DIGITS)
        return gap_base32(c)-gains32(c, gamma)

    lo, hi = DIGITS//12, DIGITS//5
    while hi-lo > 1:
        mid = (lo+hi)//2
        value = gap(mid)
        if value.hi < 0:
            lo = mid
        else:
            assert value.lo > 0
            hi = mid
    assert gap(lo).hi < 0 < gap(hi).lo
    return lo


def main():
    replays = check_base()
    trees = {}
    for E, d, r in ((4, 2, F(1, 8)), (3, 3, F(1, 5)), (4, 2, F(32, 41)),
                    (3, 3, F(1, 2)), (4, 3, F(1, 8))):
        value, nodes = ticket_tree(E, d, r)
        assert tickets(E, d, r) == value
        trees[f"E={E},d={d},r={r}"] = dict(histories=nodes, gain=str(value))
    roots = {name: bracket(gamma) for name, gamma in
             (("0+", F(0)), ("1/2", F(1, 2)), ("1", F(1)), ("2", F(2)), ("none", None))}
    assert all(x > y for x, y in zip(list(roots.values()), list(roots.values())[1:]))
    print(json.dumps(dict(packet_transitions=replays, auxiliary_trees=trees,
                          denominator=DIGITS, strict_lower_numerators=roots), indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()

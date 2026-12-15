"""Exact labelled queue checks for anchors/multi.md."""

import json
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product


def check(got, want):
    if got != want:
        raise ValueError(f"got {got!r}, expected {want!r}")


def stationary(states, rows, denominator):
    """Solve the balance equations, then check every column, including the omitted one."""
    n = len(states)
    for s in states:
        check(sum(rows[s].values()), denominator)
        check(set(rows[s]).issubset(states), True)
    a = [[Q(rows[s][u] - denominator * (s == u)) for s in states] + [Q(0)]
         for u in states[:-1]] + [[Q(1)] * (n + 1)]
    for i in range(n):
        j = next(k for k in range(i, n) if a[k][i])
        a[i], a[j] = a[j], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for k in range(n):
            if k != i and a[k][i]:
                a[k] = [x - a[k][i] * y for x, y in zip(a[k], a[i])]
    pi = {s: row[-1] for s, row in zip(states, a)}
    check(sum(pi.values()), 1)
    check(min(pi.values()) >= 0, True)
    for u in states:
        check(sum(pi[s] * rows[s][u] for s in states), denominator * pi[u])
    return pi


def take(mask, count):
    selected = 0
    while mask and count:
        bit = mask & -mask
        selected |= bit
        mask ^= bit
        count -= 1
    return selected


class Epoch:
    def __init__(self, d, residents, live):
        self.labels = (1 << d) - 1
        self.before = self.residents = residents
        self.live = live
        self.tested = self.y = self.t = self.f = 0

    def slot(self, send):
        check(send.bit_count() <= 2, True)
        check(send & (self.residents | ~self.labels), 0)
        tests = self.residents | send
        self.tested |= tests
        self.residents = tests & ~self.live
        self.y += (tests & self.live).bit_count()
        self.t += send.bit_count() + tests.bit_count()
        self.f += self.residents.bit_count()

    def totals(self):
        # Add one exit and one delivery per terminal packet. Initial residents
        # already received their first hop in the preceding epoch.
        drain = self.residents.bit_count()
        check(self.t + drain + self.before.bit_count(), 2 * (self.y + drain) + self.f)
        return self.y, self.t, self.f


# A local state stores (resident labels, remembered working labels).
TYPES = ("20", "22", "31", "32", "33")
PRICE = Q(63, 50)


def kind(state):
    residents, good = state
    return f"{(residents | good).bit_count()}{residents.bit_count()}"


def memories(d):
    return [(r, g) for r, g in product(range(1 << d), repeat=2) if not r & g]


@cache
def opening(state, live):
    r, good = state
    send = take(good, max(0, 2 - r.bit_count()))
    e = Epoch(3, r, live)
    e.slot(send)
    changed = r ^ e.residents
    return bool(changed & take(e.tested, 2)), bool(changed)


@cache
def trigger(state, live, alarm):
    r, good = state
    e = Epoch(3, r, live)
    e.slot(take(good, max(0, 2 - r.bit_count())))
    repeat = kind(state) == "32" and e.residents == r and not alarm
    for slot in range(2, 11):
        send = take(e.tested & ~e.residents, 2)
        if slot == 2 and (e.residents.bit_count() == 1 or repeat):
            send |= e.labels & ~e.tested
        e.slot(send)
    return (e.residents, take(e.tested & ~e.residents, 2)), e.totals()


def coupled(mode):
    """Check row invariance under every relabelling and replay the first copy."""
    local = [s for s in memories(3) if kind(s) in TYPES]
    check(len(local), 13)
    states = list(product(TYPES, repeat=2))
    rows, rewards = {}, {}
    for a, b in product(local, repeat=2):
        row = Counter()
        for x, z in product(range(8), repeat=2):
            if mode in ("two", "all"):
                j = int(mode == "all")
                alarm_a, alarm_b = opening(b, z)[j], opening(a, x)[j]
            else:
                alarm_a = alarm_b = mode == "flag"
            u, _ = trigger(a, x, alarm_a)
            v, _ = trigger(b, z, alarm_b)
            for s, mask in ((u, x), (v, z)):
                check(opening(s, mask), (False, False))
                after, cost = trigger(s, mask, False)
                check(after, s)
                check(cost, rewards.setdefault(kind(s), cost))
            row[kind(u), kind(v)] += 1
        check(row, rows.setdefault((kind(a), kind(b)), row))

    pi = stationary(states, rows, 64)
    for a, b in states:
        check(pi[a, b], pi[b, a])
    mass = {a: sum(pi[a, b] for b in TYPES) for a in TYPES}
    y, t, f = [sum(mass[a] * rewards[a][i] for a in TYPES) / 10 for i in range(3)]
    d, c = mass["33"], mass["32"]
    check(c, Q(1, 4) + d)
    check((y, f), (Q(6, 5) + 71 * d / 80, Q(5, 4) + 9 * d / 8))
    check(t, 2 * y + f)
    p = pi["32", "33"]
    if mode in ("all", "two"):
        check(rows["32", "32"]["33", "33"], 1)
        check(rows["32", "33"]["33", "32"], int(mode == "two"))
        check(7 * d, c / 4 - (p / 8 if mode == "all" else 0))
    else:
        check(7 * d, c if mode == "ignore" else 0)
        for a, b in states:
            check(pi[a, b], mass[a] * mass[b])
        if mode == "ignore":
            # Independent clocks also allow just one of the groups to redraw.
            # Together with neither and both this covers every redraw mixture.
            for i in (0, 1):
                flow = Counter()
                for s in states:
                    for u, count in rows[s].items():
                        dest = (u[0], s[1]) if i == 0 else (s[0], u[1])
                        flow[dest] += pi[s] * count / 64
                check(flow, pi)
    return dict(y=2 * y, f=2 * f, support=2 * (PRICE * y - f), d=d, p_32_33=p)


def clocks():
    cases = {m: coupled(m) for m in ("ignore", "two", "all", "flag")}
    values = [v["support"] for v in cases.values()]
    check(values, [Q(67, 128), Q(4191, 8000), Q(222785631931, 425264384000),
                   Q(131, 250)])
    check(values[2] - values[1], cases["all"]["p_32_33"] / 4000)
    check(all(a < b for a, b in zip(values, values[1:])), True)
    # The other corners of the b=10 single-circuit curves in spare-side.md.
    other = [(0, 0), (1, 1), (Q(839, 640), Q(89, 64)), (Q(11, 8), Q(83, 56))]
    check(all(2 * (PRICE * y - f) < values[0] for y, f in other), True)
    # At b=9 the slope 9/7 above one and slope 1 below one meet at fixed.
    check(1 < PRICE < Q(9, 7), True)
    check(2 * (PRICE - 1), Q(13, 25))
    return dict(b10=cases, b9=2 * (PRICE - 1), extra_gain=values[2] - values[1],
                joint_blocked=Q(1, 64), independent_alarm_prediction=Q(1, 32) ** 2)


def search(d, b, delay, state, live):
    r, g = state
    e = Epoch(d, r, live)
    e.slot(0 if delay and r.bit_count() == 3 else g)
    for _ in range(1, b):
        send = take(e.tested & ~e.residents, 2)
        send |= take(e.labels & ~e.tested, 2 - send.bit_count())
        e.slot(send)
    return (e.residents, take(e.tested & ~e.residents, 2)), e.totals()


def search_law(d, b, delay=False):
    rows, rewards = {}, {}
    for r, g in memories(d):
        q = r.bit_count()
        if g.bit_count() != min(2, d - q):
            continue
        row = Counter()
        for x in range(1 << d):
            s, _ = search(d, b, delay, (r, g), x)
            h = s[0].bit_count()
            check(s[1].bit_count(), min(2, d - h))
            after, cost = search(d, b, delay, s, x)
            check(after, s)
            check(cost, rewards.setdefault(h, cost))
            row[h] += 1
        check(row, rows.setdefault(q, row))
    pi = stationary(list(range(d + 1)), rows, 1 << d)
    if d == 4:
        counts = {2: [4, 4, 3, 4, 1], 3: [2, 6, 3, 4, 1], 4: [1, 4, 6, 4, 1]}
        for q, tests in enumerate([2, 3, 4, 3 if delay else 4, 4]):
            check([rows[q][i] for i in range(5)], counts[tests])
    y, t, f = [sum(pi[q] * rewards[q][i] for q in pi) / b for i in range(3)]
    check(t, 2 * y + f)
    return y, f, list(pi.values())


def spares():
    results = {}
    for b in (3, 5, 6, 9, 10, 17, 18):
        y3, f3, _ = search_law(3, b)
        y4, f4, full = search_law(4, b)
        yw, fw, wait = search_law(4, b, True)
        check((y3, f3), (Q(11, 8), Q(83, 56)))
        check((y4, f4), (Q(13, 8), Q(1377, 728)))
        check((yw, fw), (y4 - Q(1, 4 * b), Q(1319, 728)))
        floor = Q(3, 2)
        weight = (floor - y3) / (yw - y3)
        check(0 <= weight <= 1, True)
        base = f3 + (floor - y3) * (f4 - f3) / (y4 - y3)
        gap = base - (f3 + weight * (fw - f3))
        check(gap, Q(29 * b - 149, 728 * (b - 1)))
        results[b] = dict(weight=weight, saved_per_slot=gap)
    check(results[10], dict(weight=Q(5, 9), saved_per_slot=Q(47, 2184)))
    return dict(full_pi=full, wait_pi=wait, full_f=f4, wait_f=fw, floor=results)


if __name__ == "__main__":
    print(json.dumps(dict(clocks=clocks(), spares=spares()), sort_keys=True, default=str))

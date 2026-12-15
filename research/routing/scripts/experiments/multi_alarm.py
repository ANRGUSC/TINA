"""Exact checks for reserved-label observations and silent redraws."""

import json
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product


PRICE = Q(63, 50)
PROBS = (Q(1, 5), Q(1, 3), Q(1, 2), Q(2, 3), Q(4, 5))


def check(got, expected):
    if got != expected:
        raise ValueError(f"got {got!r}, expected {expected!r}")


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def matchable(graph):
    """One neighbor mask per source. Allow idling in every source position."""
    family = {0}
    for neighbors in graph:
        family |= {a | i for a in family for i in bits(neighbors & ~a)}
    return frozenset(family)


def projection():
    families = Counter()
    for sources in (1, 2, 3):
        for labels in (1, 2, 3, 4):
            for graph in product(range(1 << labels), repeat=sources):
                families[matchable(graph)] += 1
    pairs = subsets = 0
    for family in families:
        for t, a in product(family, repeat=2):
            if not t:
                continue
            pairs += 1
            b = t
            for i in bits(a & ~t):
                if b | i in family:
                    b |= i
            rank = max(c.bit_count() for c in family if not c & ~(a | t))
            check(b.bit_count(), rank)
            fixed = b & ~t
            for x in family:
                if not x & ~a:
                    subsets += 1
                    check(t | (x & fixed) in family, True)
                    check((x & ~fixed).bit_count() <= t.bit_count(), True)
    # AB/A. Pinning the first source to A leaves the second unable to send B.
    check(3 in matchable((3, 1)), True)
    check(2 in matchable((1,)), False)
    # AB with just one source. While recovering, monitor A on opening and
    # probe B in slot two. There is no matching for both vacant labels.
    one = matchable((3,))
    check(3 in one, False)
    for first, second in product(range(4), repeat=2):
        q = 0
        for live in (first, second):
            for label in (1, 2):
                send = label & ~q
                check(send in one, True)
                q = (q | send) & ~live
                check(q & label, label & ~live)
            check(q, 3 ^ live)
    return dict(graphs=sum(families.values()), families=len(families),
                pairs=pairs, restricted_actions=subsets, recovery_paths=16)


def weight(s, n, mask):
    j = mask.bit_count()
    return s.numerator ** j * (s.denominator - s.numerator) ** (n - j)


def alarm(s, k, old, fresh):
    w = s.denominator ** k
    a = max(s.numerator, s.denominator - s.numerator) ** k
    return Q(w - a, w - weight(s, k, old)) if old != fresh else Q(0)


def thinning():
    rows = 0
    for s, k in product(PROBS, range(1, 6)):
        delta = max(s, 1 - s) ** k
        for old in range(1 << k):
            rows += 1
            mass = [Q(0)] * 4
            for new in range(1 << k):
                accept = alarm(s, k, old, new)
                check(0 <= accept <= 1, True)
                if new == old:
                    check(accept, 0)
                for x in range(4):
                    mass[x] += weight(s, k + 2, new | (x << k)) * accept
            for x in range(4):
                check(mass[x], s.denominator ** k * (1 - delta) * weight(s, 2, x))
    # The actual bit given acceptance need not have the virtual bit's law.
    s = Q(1, 3)
    live = (1 - s) * s * alarm(s, 1, 0, 1) / (1 - max(s, 1 - s))
    check(live, Q(2, 3))
    return dict(old_words=rows, accepted_live_at_one_third=live)


# Sources AB/C. The monitor C is tested even when both outside exits fail.
OUT, C = 3, 4


@cache
def epoch(queue, live, second, third):
    start = queue.bit_count()
    y = t = f = 0
    for chosen in (0, second, third):
        check(chosen in (0, 1, 2), True)
        send = (C | chosen) & ~queue
        tests = send | queue
        queue = tests & ~live
        y += (tests & live).bit_count()
        f += queue.bit_count()
        t += send.bit_count() + tests.bit_count()
    drain = queue.bit_count()
    check(t + drain + start, 2 * (y + drain) + f)
    return queue, (y, f)


def active(v):
    return 2 if v & C else 1


def copies(p, v, actual, shadow):
    target = active(v)
    send = target & ~v
    pn, real = epoch(p, actual, send, send)
    vn, virtual = epoch(v, shadow, target, target)
    check((pn, vn), (p, v))
    return (*real, *virtual)


@cache
def reward(p, v):
    # Untested bits do not affect the repeated schedule.
    return copies(p, v, 7 ^ p, 7 ^ v)


def extra(p, v):
    return (p & OUT & ~v).bit_count()


def transition(s, p, v, initial=False):
    row = Counter()
    delta = max(s, 1 - s)
    survive = skipped = retained = Q(0)
    for live in range(8):
        prob = Q(weight(s, 3, live), s.denominator ** 3)
        accept = Q(1) if initial else alarm(s, 1, int(not (p & C)), int(bool(live & C)))
        for flag, h, chance in ((False, 0, 1 - accept),
                                (True, C, accept * s), (True, 0, accept * (1 - s))):
            if not chance:
                continue
            mass = prob * chance
            if flag:
                shadow = (live & OUT) | h
                target = 1 if h else 2
                vn, _ = epoch(v, shadow, target, target)
                # Restore outcomes of any absent old virtual residents.
                other = v & OUT & ~target
                pn, _ = epoch(p, live, target, other or target)
                check(vn & OUT & ~pn, 0)
            else:
                shadow = 7 ^ v
                vn = v
                send = active(v) & ~v
                pn, _ = epoch(p, live, send, send)
                skipped += mass
            check(copies(pn, vn, live, shadow), reward(pn, vn))
            kept = p & OUT & ~v & ~live
            added = 0 if flag else active(v) & ~v & ~live
            new_extra = pn & OUT & ~vn
            check(new_extra & ~(kept | added), 0)
            survive += mass * kept.bit_count()
            if flag and kept & new_extra:
                retained += mass
            row[pn, vn] += mass
    check(sum(row.values()), 1)
    check(skipped, 0 if initial else delta)
    check(survive, (1 - s) * extra(p, v))
    return row, retained


def replay(s):
    """Average settled copy rates over four draw intervals of unequal length."""
    weights = (1, 3, 2, 4)
    dist, _ = transition(s, 0, 0, True)
    rows = {}
    delta = max(s, 1 - s)
    means = [Q(0)] * 4
    tail = retained = previous = Q(0)
    for j, duration in enumerate(weights):
        if j:
            new = Counter()
            for state, prob in dist.items():
                if state not in rows:
                    rows[state] = transition(s, *state)
                row, carry = rows[state]
                retained += prob * carry
                for destination, chance in row.items():
                    new[destination] += prob * chance
            dist = new
        check(sum(dist.values()), 1)
        for i in (0, 1):
            check(sum(w for q, w in dist.items() if not (q[i] & C)), s)
        e = sum(prob * extra(*state) for state, prob in dist.items())
        check(e <= (1 - s) * previous + (delta if j else 0), True)
        previous = e
        tail += e * Q(duration, sum(weights))
        for state, prob in dist.items():
            for i, count in enumerate(reward(*state)):
                means[i] += prob * count * Q(duration, 3 * sum(weights))
    check(retained > 0, True)
    check(0 < tail <= delta / s, True)
    y, f, Y, F = means
    gap = PRICE * (Y - y) + f - F
    # Remove C on both sides. Its mean rates agree even with biased exits.
    check(Y - y <= delta, True)
    check(f - F <= tail, True)
    check(gap <= (PRICE + 1 / s) * delta, True)
    check(Y * (2 * y + f) <= y * (2 * Y + F) + (F + Y / s) * delta, True)
    # Rank two, one internal observer.
    check(gap <= PRICE + 1 + (PRICE + 1 / s) * 2 * delta, True)
    return dict(y=y, f=f, virtual_y=Y, virtual_f=F, extra=tail, support_gap=gap)


def groups(n):
    """A marginal transition check for n fair copies of the two-test rule."""
    states = ("20", "22", "31", "32", "33")
    words = 4 ** (n - 1)
    d = Q(1, 4 * (7 * words - 1))
    pi = dict(zip(states, (Q(1, 4) - d / 8, Q(1, 4) - 2 * d, Q(1, 4) + d / 8,
                           Q(1, 4) + d, d)))
    next_pi = Counter()
    for old, mask in product(states, range(8)):
        i = (mask & 3).bit_count()
        # Of all fresh outside pair words, exactly one reproduces the past.
        for silent, count in ((True, 1), (False, words - 1)):
            full = old == "33" or i == 1 or (old == "32" and i == 2 and silent)
            h = mask.bit_count() if full else i
            after = f"3{h}" if full and h else f"2{h}"
            next_pi[after] += pi[old] * Q(count, 8 * words)
    check(next_pi, pi)
    check(sum(pi.values()), 1)
    y = sum(p * count / 10 for p, count in zip(pi.values(), (20, 0, 19, 9, 0)))
    f = sum(p * int(state[1]) for state, p in pi.items())
    gap = n * (Q(131, 500) - PRICE * y + f)
    check(gap, Q(27 * n, 16000 * (7 * words - 1)))
    return gap


def budget(s, m):
    delta = max(s, 1 - s)
    k = next(h for h in range(1, m + 1) if h * (1 - delta) >= delta) * m.bit_length()
    check(k <= m and m * delta ** k <= 1, True)

    def loss(i):
        return (PRICE + 1) * i + (PRICE + 1 / s) * m * delta ** i

    best = min(range(1, m + 1), key=loss)
    return dict(k=k, bound=loss(k), best_k=best, best_bound=loss(best))


def main():
    gaps = {n: groups(n) for n in (1, 2, 3, 4, 8, 16)}
    check(gaps[1], Q(131, 500) - Q(67, 256))
    check(gaps[2], Q(1, 8000))
    check(gaps[3], Q(27, 592000))
    budgets = {str(s): budget(s, 1024) for s in (Q(1, 2), Q(1, 3))}
    check(budgets["1/2"], dict(k=11, bound=Q(2649, 100), best_k=10, best_bound=Q(1293, 50)))
    check(budgets["1/3"]["best_k"], 16)
    rates = {str(s): replay(s) for s in PROBS}
    check(rates["1/2"], dict(y=Q(91, 120), f=Q(545, 512), virtual_y=Q(5, 6),
                             virtual_f=Q(2789, 2560), extra=Q(159, 1280),
                             support_gap=Q(139, 2000)))
    print(json.dumps(dict(projection=projection(), thinning=thinning(),
                          copies_gap=gaps, rank_1024=budgets, replay=rates),
                     sort_keys=True, default=str))


if __name__ == "__main__":
    main()

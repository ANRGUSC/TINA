"""Finite checks for the route-count / redraw-rate scaling theorem."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import json


def simulate(delay, b, epochs, policy):
    # Two fair two-link routes. Masks have entries in low bits, exits in high.
    # One common redraw with probability 1/2, so transitions have mass /32.
    def weight(x, y):
        return 1 + 16 * (x == y)

    cur = {(h, 0): (1 if delay == 1 else weight(h[0], h[1]))
           for h in product(range(16), repeat=delay)}
    previous = sum(cur.values())
    y = f = live = trapped = past = final = Q()
    for epoch in range(epochs):
        nxt = defaultdict(int)
        admissions = failures = opp = traps = end = 0
        for (h, q), mass in cur.items():
            good = h[0] & (h[0] >> 2)
            if policy == 'first':
                options = [good & -good]
            elif policy == 'uniform':
                options = [a for a in (1, 2) if a & good] or [1, 2]
            else:
                vacant = 3 ^ q
                options = [vacant & -vacant]
            for x in range(16):
                ent, exits = x & 3, x >> 2
                w = weight(h[-1], x) * mass * (2 // len(options))
                for offer in options:
                    state = q
                    for _ in range(b):
                        a = offer
                        if policy == 'queues':
                            free = 3 ^ state
                            a = free & -free
                        new = a & ent & ~state
                        state = (state | new) & ~exits
                        opp += w * bool(a & ent & exits)
                        admissions += w * bool(new)
                        traps += w * bool(new & ~exits)
                        failures += w * state.bit_count()
                    nxt[h[1:] + (x,), state] += w
                    end += w * state.bit_count()
        total = sum(nxt.values())
        assert total == previous * 64
        previous, cur = total, nxt
        assert Q(end, total) == Q(3, 4) * final + Q(traps, total)
        assert failures <= b * end
        if policy != "queues":
            assert failures == b * end  # a held offer can trap only in slot one
        past += final
        final = Q(end, total)
        y += Q(admissions, total)
        f += Q(failures, total)
        live += Q(opp, total)
        trapped += Q(traps, total)

    assert trapped == past / 4 + final
    size = epochs*b
    y, f, live, traps = [n / size for n in (y, f, live, trapped)]
    z = Q(1, 2)**delay
    base = (1 + 3*z)/4
    upper = base + (1-z)/(4*b)
    assert y <= live + traps
    assert 3*past/4 <= epochs*f <= past + final
    if policy == 'queues':
        assert y <= Q(1, 2)
    else:
        assert y <= upper and live <= base
        if policy == 'first':
            assert live == base * Q(7, 16)
            assert live-y <= Q(epochs-1, size)
        if policy == 'uniform' and delay == 1:
            assert y >= upper * Q(7, 16)
    return dict(epochs=epochs, delay=delay, policy=policy, b=b,
                y=y, live=live, trapped=traps, f=f)


def empty_reward(b, a, x):
    ent, exits = x & 3, x >> 2
    return Q(bool(ent & a)) * (1 if exits & a else Q(1, b))


def repeats():
    # Two copies of a command in a frozen block with a fresh draw lose
    # the storage bonus on every use after the first. Check all words,
    # including idle, starting empty and averaging over fresh masks.
    count = 0
    for b in (2, 3, 8):
        for word in product((0, 1, 2), repeat=5):
            loss = Q()
            for x in range(16):
                state = 0
                for a in word:
                    actual = 0
                    for _ in range(b):
                        new = a & x & ~state
                        state = (state | new) & ~(x >> 2)
                        actual += bool(new)
                    loss += (empty_reward(b, a, x) - Q(actual, b)) / 16
            uses = [a for a in word if a]
            assert loss == Q(len(uses)-len(set(uses)), 4*b)
            count += 1
    return count


def main():
    rows = [simulate(age, b, 4, policy)
            for age, b, policy in product((1, 2), (2, 3),
                                           ('uniform', 'first', 'queues'))]
    # Average queue rates interpolate through the first two fixed-d values.
    assert (Q(25, 72)-Q(1, 4))/(Q(7, 16)-Q(1, 4)) == Q(14, 27)
    crossings = []
    for b in (2, 3, 8):
        base = Q(1, 4)
        full = base + base/b
        thresholds = [(Q(1, 2)-w)/(1-w) for w in (base, full)]
        assert thresholds == [Q(1, 3), Q(b-1, 3*b-1)]
        crossings.append(dict(b=b, small=thresholds[0], large=thresholds[1]))
    return dict(status='pass', finite=rows, words=repeats(), crossings=crossings)


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, default=str, sort_keys=True))

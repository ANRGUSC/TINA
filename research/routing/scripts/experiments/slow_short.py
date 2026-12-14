"""Replay the age-two response from every settled configuration.

The two fast lanes use bits 1 and 2. Late C uses bit 4.
Every cost is an integer after weighting masks out of 32.
"""
from itertools import product
import json

W = (1, 5, 5, 5, 5, 5, 5, 1)
LANES = (1, 2, 4)
DEAD = (0, 7, 4)
STATES = (DEAD,) + tuple((z, q, i) for z, q, i in product(range(8), range(8), LANES)
                         if z & i and not z & q)


def first(z):
    return z & -z


def epoch(q, old, j, z):
    d = -3 * (z == 0)
    for _ in range(3):
        if old != j or q & j:
            d += 1
        else:
            q |= j
        q &= ~z
        old = j
    return q, d


def canonical(s):
    mirror = tuple((z & 4) | ((z & 2) >> 1) | ((z & 1) << 1) for z in s)
    return min(s, mirror)


def event(s, x, y, z, other=None):
    old, q, i = s
    q, a = epoch(q, i, x, z)
    pair = z & 3
    if pair != old & 3:
        j = x if x & pair else first(pair) if pair else 4
        if other is not None:
            j = other
    else:
        assert other is None
        j = y
    q, b = epoch(q, x, j, z)
    if not z:
        return a+b+q.bit_count()-3, DEAD
    k = j if j & z else first(z)
    dest = z, q, k
    assert dest in STATES
    return a+b+(j != k), canonical(dest)


def main():
    assert len(STATES) == 28
    deadrow = None
    prices = []
    rows = {}
    plans = tied = 0
    for s in STATES:
        old, q, i = s
        words = product(LANES, repeat=2) if s == DEAD else [(i, i)]
        for x, y in words:
            table = [event(s, x, y, z) for z in range(8)]
            price = sum(w*loss for w, (loss, _) in zip(W, table))
            row = tuple(sorted((w, t) for w, (_, t) in zip(W, table)))
            assert table[old] == (0, canonical(s))
            if s == DEAD:
                prices.append(price)
                assert price == {(0, 0): 87, (0, 1): 107,
                                 (1, 0): 76, (1, 1): 91}[x != 4, y != 4]
                assert price-87 >= 11 * ((y != 4) - (x != 4))
                if deadrow is None:
                    deadrow = row
                assert row == deadrow
            else:
                predicted = 42 if i != 4 else 53 if old == 4 else 68-W[old]
                assert price == predicted + q.bit_count()
                rows[s] = price, row
            for pair, action in product(range(4), LANES):
                if pair == old & 3:
                    continue
                extra = mass = 0
                same = True
                for z in (pair, pair+4):
                    base = table[z]
                    alt = event(s, x, y, z, action)
                    extra += W[z] * (alt[0]-base[0])
                    mass += W[z]
                    same &= base == alt
                assert same or extra >= mass
                plans += 1
                tied += same
    for s, row in rows.items():
        assert row == rows[canonical(s)]
    assert plans == 324
    print(json.dumps(dict(settled=len(STATES), dead_prices=prices, partial_plans=plans,
                          identical_after_symmetry=tied, strictly_costlier=plans-tied),
                     indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()

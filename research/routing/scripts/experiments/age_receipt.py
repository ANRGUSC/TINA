"""Delayed aggregate receipts. Exact checks of cutoff compression and probing."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json

from age_payoff import analyze, cycles, relay


def paths(law, lag, a, b):
    """Enumerate full paths on [cutoff, now] with common integer denominator."""
    active = [x for x, m in enumerate(law) if m]
    total = sum(law)
    for history in product(active, repeat=lag+1):
        w = law[history[0]]
        for x, y in zip(history, history[1:]):
            w *= a*law[y] + (b-a)*total*(x == y)
        if w:
            yield history, w


def check(table, law, ages, lag, a=1, b=3):
    """Within each reported history, merge cutoff masks by payoff vector.

    Compare the conditional mean of EVERY row before accepting a merge.
    Also check the optimal expected value against the separate age filter.
    """
    profiles = list(zip(*table))
    reveal = [sum(1 << i for i, age in enumerate(ages) if age <= lag-j)
              for j in range(lag+1)]
    cells = defaultdict(lambda: defaultdict(int))
    for history, w in paths(law, lag, a, b):
        key = history[0], tuple(x & m for x, m in zip(history, reveal))
        cells[key][history[-1]] += w
    value = total = 0
    compressed = {}
    for (x, reports), joint in cells.items():
        mass = sum(joint.values())
        total += mass
        payoff = tuple(sum(m*row[y] for y, m in joint.items()) for row in table)
        value += max(payoff)
        key = profiles[x], reports
        if key in compressed:
            old, base = compressed[key]
            assert all(v*base == u*mass for v, u in zip(payoff, old))
        else:
            compressed[key] = payoff, mass
    assert total == sum(law)*(b*sum(law))**lag
    cap = [min(lag, age) for age in ages]
    expected = analyze(table, [F(w, sum(law)) for w in law], cap, F(a, b))
    assert F(value, total) == expected['lower'] == expected['upper']
    return len(cells), len(cells)-len(compressed), F(value, total)


def probe():
    """Replay every distinct shared-relay row from both possible initial loads."""
    table, n = cycles(0, list(product((1, 2), (4, 8))), relay, 16, 2)
    tested = 0
    for row, word in table.items():
        levels = sorted(set(row))
        gap = min((y-x for x, y in zip(levels, levels[1:])), default=1)
        repeats = 1+int(F(4, len(word))/gap)  # B=1. Use full periods.
        for x, q in product(range(16), range(2)):
            score = 0
            for a in word*repeats:
                q, deliveries = relay(x, q, a, 2)
                score += deliveries
            measured = F(score, 2*len(word)*repeats)
            assert 2*abs(measured-row[x]) < gap
            assert min(levels, key=lambda t: abs(t-measured)) == row[x]
            tested += 1
    assert n == 11 and len(set(zip(*table))) < 16
    return list(table), tested


def independent():
    """All dead, then exactly one fresh live bit. Both paths still fail."""
    old = [1, 2, 4, 8]
    for lag, r in product((1, 2, 5), (F(1, 3), F(1, 2))):
        z = (1-r)**lag
        forecasts = []
        for x in old:
            pair = [0, 0]
            for y in range(16):
                flips = (x ^ y).bit_count()
                p = (1-z)**flips*(1+z)**(4-flips)/16
                for i, mask in enumerate((3, 12)):
                    pair[i] += p*((y & mask) == mask)
            forecasts.append(pair)
        informed = sum(map(max, forecasts))/4
        pooled = max(map(sum, zip(*forecasts)))/4
        assert informed-pooled == z*(1-z)/4 > 0
    return 6


def tests():
    reroute, tested = probe()
    star = [[x & 1 for x in range(8)], [(x >> 1).bit_count() for x in range(8)]]
    pair = [[int(x & m == m) for x in range(16)] for m in (3, 12)]
    cases = [check(star, law, ages, lag)
             for law in ([1]*8, [1+8*(x.bit_count() == 2) for x in range(8)],
                         [int(x in (0, 3, 5, 6)) for x in range(8)])
             for lag in (1, 2) for ages in product(range(3), repeat=3)]
    for table in (pair, reroute):
        for ages in ((0, 1, 2, 3), (1, 3, 3, 3), (3, 3, 3, 3)):
            cases.append(check(table, [1]*16, ages, 2, 1, 2))
    assert cases[-4][2] == F(1, 4)+F(3, 16)*F(1, 4)
    assert cases[-1][1] > 0 and cases[-4][1] > 0
    return dict(status='pass', histories=len(cases), cells=sum(c[0] for c in cases),
                merged=sum(c[1] for c in cases), relay_rows=len(reroute),
                frozen_probes=tested, independent_checks=independent(),
                pair_value=str(cases[-4][2]), relay_value=str(cases[-1][2]))


if __name__ == '__main__':
    print(json.dumps(tests(), indent=2, sort_keys=True))

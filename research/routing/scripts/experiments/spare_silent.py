"""Copy/fresh coupling and the effect of reporting a redraw after slot one."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
import json


def labels(mask):
    """One-hot labels, in the fixed tie order."""
    while mask:
        j = mask & -mask
        yield j
        mask ^= j


def first(mask, count):
    return sum(list(labels(mask))[:count])


def replay(old, choices, failed):
    """Follow the copy actions until the first visible difference, then idle."""
    resident = old
    seen = 0
    order = []
    same = True
    for sent in choices:
        tested = resident | (sent if same else 0)
        order.extend(labels(tested & ~seen))
        seen |= tested
        resident = tested & failed
        same = same and resident == old
    return order


def coupling(m, b, stats):
    d = m + 1
    all_labels = (1 << d) - 1
    for old in range(1, all_labels + 1):
        live = all_labels ^ old
        i = old.bit_count()
        # At least one resident, so every subset of vacancies is feasible.
        actions = [a for a in range(all_labels + 1) if a & old == 0]
        for choices in product(actions, repeat=b):
            order = replay(old, choices, old)
            stats['copy_paths'] += 1
            if len(order) < d:
                stats['silent'] += 1
                missing = live & ~sum(order)
                assert missing and all(missing & a == 0 for a in choices)
                assert sum((live & ~a).bit_count() for a in choices[1:]) >= b - 1
                continue
            initial = choices[0] == live
            stats['full_opener' if initial else 'forced_later'] += 1
            counts = Counter()
            for failed in range(all_labels + 1):
                fresh = replay(old, choices, failed)
                stats['fresh_replays'] += 1
                if len(fresh) == d:
                    k = (sum(fresh[:m]) & failed).bit_count()
                    counts[k, failed.bit_count()] += 1
                if not initial and failed & ~order[-1] == old:
                    assert fresh == order
            if initial:
                for k in range(m + 1):
                    assert counts[k, k] == counts[k, k + 1] == comb(m, k)
            else:
                assert order[-1] & live
                assert counts[i, i] >= 1 and counts[i, i + 1] >= 1


def flagged(m, b, s, stats):
    """All possible settled entry queues, one redraw, then one copy."""
    d = m + 1
    all_labels = (1 << d) - 1
    q = 1 - s
    for old, omitted in product(range(all_labels), labels(all_labels)):
        if old & omitted:
            continue
        opener = all_labels ^ omitted
        assert opener.bit_count() == m
        mass = Counter()
        delivered = failures = 0
        for failed in range(all_labels + 1):
            stats['flagged_replays'] += 1
            k = failed.bit_count()
            hit = opener & failed
            # On redraw probe the last label iff there are mixed outcomes.
            marked = all_labels if hit not in (0, opener) else opener
            resident = marked & failed
            assert resident.bit_count() <= m
            assert (marked == all_labels) == (0 < hit.bit_count() < m)
            weight = q**k * s**(d-k)
            mass[marked == all_labels, resident.bit_count()] += weight
            # A reported copy keeps the same marks, even if the opener
            # carries only residents. Check every later omission explicitly.
            live = marked & ~resident
            for t in range(b):
                sent = first(live, m - resident.bit_count() if t == 0 else m)
                tested = resident | sent
                delivered += weight * sent.bit_count()
                failures += weight * resident.bit_count()
                if t == 0:
                    assert tested.bit_count() == m
                else:
                    assert (live & ~sent).bit_count() == (live == all_labels)
                assert tested & failed == resident
                assert tested | marked == marked
        assert sum(mass.values()) == 1
        assert mass[False, m] == q**m and mass[False, 0] == s**m
        assert mass[True, d] == 0
        assert mass[True, m] == m*s*q**m > 0
        if m == 2 and s == Fraction(1, 2):
            assert delivered/b == Fraction(5, 4) - Fraction(1, 2*b)
            assert failures/b == Fraction(5, 4)
            if b == 10:
                assert 1 + Fraction(114, 91)*(delivered/b - 1) - failures/b == Fraction(1, 1820)
    return str(m*s*q**m)


def main():
    stats = Counter()
    gaps = {}
    for m in (1, 2, 3):
        for b in (2, 3):
            coupling(m, b, stats)
    for m in (2, 3):
        for b in (2, 3, 10):
            for s in (Fraction(1, 2), Fraction(2, 3)):
                gaps[f'm={m},s={s}'] = flagged(m, b, s, stats)
    assert gaps['m=2,s=1/2'] == '1/4'
    print(json.dumps({'checks': stats, 'flagged_L_m': gaps}, indent=2))


if __name__ == '__main__':
    main()

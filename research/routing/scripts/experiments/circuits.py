"""Exhaust relay-set decompositions. Uses only the Python standard library."""

from collections import Counter
from itertools import product
from math import comb


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def subsets(mask):
    s = mask
    while True:
        yield s
        if s == 0:
            return
        s = (s - 1) & mask


def matchable(rows):
    """Choose at most one distinct label per row, retaining partial matchings."""
    covered = {0}
    for row in rows:
        covered |= {s | j for s in covered for j in bits(row & ~s)}
    return covered


def components(U, family):
    parts = list(bits(U))
    for dep in subsets(U):
        if dep in family or any(dep ^ i not in family for i in bits(dep)):
            continue
        union, rest = 0, []
        for block in parts:
            if dep & block:
                union |= block
            else:
                rest.append(block)
        parts = rest + [union]
    return sorted(parts)


def check(rows, stats):
    U = 0
    for row in rows:
        U |= row
    d = U.bit_count()
    family = matchable(rows)
    m = max(map(int.bit_count, family))
    parts = components(U, family)
    stats['graphs'] += 1
    stats['multiple components'] += len(parts) > 1
    stats['at least two spare labels'] += d > m + 1
    for S in subsets(U):
        assert (S in family) == all((S & B) in family for B in parts)
    if d != m + 1:
        return
    stats['one spare'] += 1
    C = sum(i for i in bits(U) if U ^ i in family)
    c = C.bit_count()
    stats[f'c={c}'] += 1
    assert c >= 2 and parts == sorted([C, *bits(U ^ C)])
    different = [0] * (d + 1)
    for S in subsets(U):
        missing = int(S & C == C)
        assert (S in family) == (not missing)
        # Independent matching calculation on each restricted graph.
        rank = max(map(int.bit_count, matchable([row & S for row in rows])))
        assert rank == S.bit_count() - missing
        different[S.bit_count()] += S.bit_count() - rank
    # Coefficients in sum_k different[k] s^k (1-s)^(d-k) equal those of s^c.
    assert different == [comb(d - c, k - c) if k >= c else 0
                         for k in range(d + 1)]


def main():
    stats = Counter()
    for n in range(1, 4):
        for d in range(1, 6):
            for rows in product(range(1 << d), repeat=n):
                check(rows, stats)
    assert matchable([3, 6]) == matchable([7, 7])
    assert components(7, matchable([3, 4])) == [3, 4]
    assert components(7, matchable([7, 4])) == [3, 4]
    assert components(15, matchable([3, 12])) == [3, 12]
    assert components(15, matchable([15, 15])) == [15]
    import json
    print(json.dumps(dict(stats), sort_keys=True))


if __name__ == '__main__':
    main()

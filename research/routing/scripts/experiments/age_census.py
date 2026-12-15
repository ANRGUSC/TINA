"""Exact mixed-age audit on all nonempty finite downsets through six labels."""
from argparse import ArgumentParser
from collections import Counter
from contextlib import ExitStack
from fractions import Fraction as Q
from functools import cache
from gzip import GzipFile
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import factorial, prod


@cache
def bits(x):
    return tuple(1 << i for i in range(x.bit_length()) if (1 << i) & x)


@cache
def subsets(x):
    return tuple(a for a in range(x + 1) if a & x == a)


@cache
def ideals(n):
    """All labelled ideals, including the void one. Bit x means x is feasible."""
    if not n:
        return 0, 1
    smaller = ideals(n - 1)
    shift = 1 << (n - 1)
    return tuple(lo | hi << shift for lo in smaller for hi in smaller if hi & lo == hi)


@cache
def orders(degrees):
    """Orders sorting a given list of vertex degrees, with all tie breaks."""
    groups = [tuple(i for i, d in enumerate(degrees) if d == value)
              for value in sorted(set(degrees))]
    return tuple(tuple(i for group in p for i in group)
                 for p in product(*(permutations(g) for g in groups)))


@cache
def images(order):
    """Subset relabelling induced by a vertex order."""
    return tuple(sum(1 << j for j, i in enumerate(order) if x & (1 << i))
                 for x in range(1 << len(order)))


@cache
def families(n):
    """Return (sorted maximal feasible masks, orbit size) for each class."""
    if not 0 <= n <= 6:
        raise ValueError("use 0 <= n <= 6")
    if not n:
        return (((0,), 1),)

    # Distinguish a vertex of minimum degree as the last vertex. Canonicalize
    # its deletion first. Its link can then be any ideal inside the deletion.
    last = 1 << (n - 1)
    full = 2 * last - 1
    incidence = [sum(1 << x for x in range(full + 1) if x & i) for i in bits(full)]
    out = {}
    for deletion, _ in families(n - 1):
        lo = sum(1 << x for x in {s for a in deletion for s in subsets(a)})
        for hi in ideals(n - 1):
            if hi & lo != hi:
                continue
            ideal = lo | hi << last
            degrees = tuple((ideal & row).bit_count() for row in incidence)
            if degrees[-1] != min(degrees):
                continue
            facets = [x for x in range(full + 1) if ideal >> x & 1
                      and not any(ideal >> (x | i) & 1 for i in bits(full ^ x))]

            # Every degree-sorted labelling occurs once per automorphism.
            best = None
            for order in orders(degrees):
                renamed = tuple(sorted(map(images(order).__getitem__, facets)))
                if best is None or renamed < best:
                    best, stabilizer = renamed, 1
                elif renamed == best:
                    stabilizer += 1
            out[best] = factorial(n) // stabilizer
    return tuple(sorted(out.items()))


def star_histories():
    """Enumerate stationary histories with fair shared redraws and an exact centre."""
    paths = histories = 0
    for older in range(4):
        for younger in range(older + 1):
            centre, leaves = Counter(), Counter()
            live = 0
            for path in product(range(8), repeat=older + 1):
                # Conditional transition weights over 16. Initial mask is uniform.
                mass = prod(1 + 8 * (x == y) for x, y in zip(path, path[1:]))
                key = (tuple(x & 4 for x in path),
                       tuple(x & 2 for x in path[:older - younger + 1]), path[0] & 1)
                a, b = int(bool(path[-1] & 4)), (path[-1] & 3).bit_count()
                centre[key] += a * mass
                leaves[key] += b * mass
                live += max(a, b) * mass
                paths += 1
            held = sum(max(centre[k], leaves[k]) for k in centre)
            rule = sum(centre[k] if k[0][-1] and not k[1][-1] else leaves[k]
                       for k in centre)
            assert held == rule
            assert Q(live - held, 8 * 16**older) == (1 - Q(1, 2)**younger) / 8
            histories += len(centre)
    return {'paths': paths, 'observations': histories}


def conflict():
    """Score both maximal actions with the centre observed live."""
    def trial(law):
        assert sum(law.values()) == 1
        p, q = [sum(w for x, w in law.items() if x & i) for i in (1, 2)]
        held = max(sum(w * (a & (4 | x)).bit_count() for x, w in law.items())
                   for a in (3, 4))
        live = sum(w * max((a & (4 | x)).bit_count() for a in (3, 4))
                   for x, w in law.items())
        covariance = law[3] - p * q
        assert live - held == min(law[0], law[3])
        assert law[0] == (1 - p) * (1 - q) + covariance
        assert live - held == (law[0] if p + q >= 1 else law[3])
        return [str(v) for v in (p, q, covariance, held, live, live - held)]

    grid = [Q(j, 6) for j in range(7)]
    for p, q in product(grid, repeat=2):
        law = {0: (1-p)*(1-q), 1: p*(1-q), 2: (1-p)*q, 3: p*q}
        row = trial(law)
        if p == q == Q(1, 2):
            fair = row
    assert fair == ['1/2', '1/2', '0', '1', '5/4', '1/4']

    # Previous 111, one shared boundary, condition on a live centre.
    # A copy and each fresh mask have relative weights eight and one.
    raw = Counter(x & 3 for x in [7] * 8 + list(range(8)) if x & 4)
    shared = trial({x: Q(w, sum(raw.values())) for x, w in raw.items()})
    assert shared == ['5/6', '5/6', '1/18', '5/3', '7/4', '1/12']
    quiet = trial({0: Q(1, 8), 1: Q(1, 8), 2: Q(1, 8), 3: Q(5, 8)})
    assert quiet == ['3/4', '3/4', '1/16', '3/2', '13/8', '1/8']
    return {'fields': ['p1', 'p2', 'covariance', 'held', 'live', 'gap'],
            'independent_grid': len(grid)**2, 'fair': fair,
            'shared_step': shared, 'quiet_limit': quiet, 'history_check': star_histories()}


def cells_and_scores(n):
    """For each stale set and current live set, sum over all completions."""
    full = (1 << n) - 1
    masks = range(full + 1)
    cells = [tuple(tuple(z | t for t in subsets(u)) for z in subsets(full ^ u))
             for u in masks]
    hits = [tuple((a & x).bit_count() for x in masks) for a in masks]
    sums = [tuple(sum(row[x] for x in xs) for block in cells for xs in block)
            for row in hits]
    return cells, hits, sums


def score(facets, cells, hits, sums):
    """Compare max of sums to sum of maxima and to common argmax."""
    held = map(max, zip(*(sums[a] for a in facets)))
    rank = []
    optimal = []
    for values in zip(*(hits[a] for a in facets)):
        best = max(values)
        rank.append(best)
        optimal.append(sum(1 << j for j, v in enumerate(values) if v == best))
    gaps = []
    for u, block in enumerate(cells):
        gap = 0
        unobserved = bits(u)
        for xs in block:
            live = 0
            common = -1
            for x in xs:
                live += rank[x]
                common &= optimal[x]
            loss = live - next(held)
            assert loss >= 0 and (loss == 0) == bool(common)
            # Independently test just two endpoints of the rank function.
            z = xs[0]  # Empty completion comes first.
            base = rank[z]
            d = sum(i for i in unobserved if rank[z | i] > base)
            endpoints = rank[z | d] == base + d.bit_count() and rank[z | (u ^ d)] == base
            assert endpoints == (loss == 0)
            gap += loss
        gaps.append(gap)
    return rank, gaps


def census(n, write):
    full = (1 << n) - 1
    masks = range(full + 1)
    pairs = list(combinations(bits(full), 2))
    supersets = [sum(1 << u for u in masks if p & u == p) for p in masks]
    cells, hits, sums = cells_and_scores(n)
    counts = Counter()
    for facets, weight in families(n):
        rank, gaps = score(facets, cells, hits, sums)
        actual = sum(1 << u for u in masks if gaps[u])
        feasible = {x for a in facets for x in subsets(a)}
        circuits = [c for c in masks if c not in feasible
                    and all(c ^ i in feasible for i in bits(c))]
        circuit_loss = pair_loss = 0
        positive = False
        for i, j in pairs:
            p = i | j
            diffs = {rank[x | p] - rank[x | i] - rank[x | j] + rank[x]
                     for x in subsets(full ^ p)}
            if 1 in diffs:
                positive = True
            if diffs != {0}:
                pair_loss |= supersets[p]
            if any(c & p == p for c in circuits):
                assert -1 in diffs
                circuit_loss |= supersets[p]

        # Test augmentation directly, independently of the rank differences.
        matroid = all(a.bit_count() >= b.bit_count() or
                      any(a | i in feasible for i in bits(b & ~a))
                      for a in feasible for b in feasible)
        assert matroid == (not positive)
        assert actual == pair_loss and circuit_loss & ~actual == 0
        missed = actual ^ circuit_loss
        assert not (matroid and missed)
        counts['classes'] += 1
        counts['representative_splits'] += 2 ** n
        counts['representative_observations'] += 3 ** n
        counts['families'] += weight
        counts['matroids'] += weight * matroid
        counts['circuit_exact_nonmatroids'] += weight * (not matroid and not missed)
        counts['circuit_inexact'] += weight * bool(missed)
        counts['splits'] += weight * (1 << n)
        counts['free'] += weight * ((1 << n) - actual.bit_count())
        counts['circuit_detected'] += weight * circuit_loss.bit_count()
        counts['circuit_missed'] += weight * missed.bit_count()
        write({'n': n, 'facets': facets, 'multiplicity': weight, 'matroid': matroid,
               'free': [u for u in masks if not gaps[u]],
               'missed': [u for u in masks if missed >> u & 1],
               'gap_numerators': gaps})

    # Independent labelled count from both slices, without any symmetry pruning.
    if n:
        small = ideals(n - 1)
        labelled = sum(1 for lo in small if lo for hi in small if hi & lo == hi)
        assert counts['families'] == labelled
    assert counts['free'] + counts['circuit_detected'] + counts['circuit_missed'] == counts['splits']
    return counts


def main():
    if not __debug__:
        raise SystemExit("Run without -O so all checks execute.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--record', help='write one JSON record per class, optionally ending in .gz')
    args = parser.parse_args()
    digest = sha256()
    with ExitStack() as stack:
        stream = None
        if args.record:
            stream = stack.enter_context(open(args.record, 'wb'))
            if args.record.endswith('.gz'):
                stream = stack.enter_context(GzipFile(filename='', mode='wb', fileobj=stream, mtime=0))

        def write(obj):
            line = (json.dumps(obj, separators=(',', ':')) + '\n').encode()
            digest.update(line)
            if stream is not None:
                stream.write(line)

        rows = [census(n, write) for n in range(7)]
    total = sum(rows, Counter())
    print(json.dumps({'by_n': rows, 'total': total, 'conflict': conflict(),
                      'records_sha256': digest.hexdigest()}, sort_keys=True))


if __name__ == '__main__':
    main()

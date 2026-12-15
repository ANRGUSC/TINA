"""Unit-cost fixed and adaptive refresh, independent fair live bits."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
import json

from age_census import bits, families, subsets


@cache
def tables(n):
    """Columns indexed by observation (F, X & F), rows by feasible action."""
    full = (1 << n) - 1
    by_budget = [[] for _ in range(n + 1)]
    columns = []
    squares = []
    for f in range(1 << n):
        by_budget[f.bit_count()].append(f)
        columns.extend((x, full ^ f) for x in subsets(f))
        for i, j in combinations(bits(full ^ f), 2):
            squares.append((f, f | i, f | j, f | i | j))
    scores = [bytes(2 * (x & a).bit_count() + (u & a).bit_count()
                    for x, u in columns) for a in range(1 << n)]
    return by_budget, squares, scores


def values(n, facets):
    """2^(n+1) times expected live hits, maximizing at each observation."""
    scores = tables(n)[2]
    best = list(map(max, zip(*(scores[a] for a in facets))))
    start = 0
    out = []
    for f in range(1 << n):
        stop = start + (1 << f.bit_count())
        out.append(sum(best[start:stop]) << (n - f.bit_count()))
        start = stop
    assert start == len(best) == 3 ** n
    return out


def matroid(facets):
    bases = set(facets)
    return len({a.bit_count() for a in bases}) == 1 and all(
        any(((a ^ i) | j) in bases for j in bits(b & ~a))
        for a in bases for b in bases for i in bits(a & ~b))


def greedy(n, rates):
    """Reach every tied maximizing continuation. Merge paths only at equal sets."""
    full = (1 << n) - 1
    active = {0}
    for k, layer in enumerate(tables(n)[0][1:], 1):
        following = set()
        for f in active:
            choices = [f | i for i in bits(full ^ f)]
            best = max(map(rates.__getitem__, choices))
            following.update(x for x in choices if rates[x] == best)
        active = following
        worst = min(map(rates.__getitem__, active)) - rates[0]
        best = max(map(rates.__getitem__, active)) - rates[0]
        optimum = max(map(rates.__getitem__, layer)) - rates[0]
        yield k, active, worst, best, optimum


def adaptive(n, rank):
    """All observation states. Counts are over 2^|U| possible completions."""
    full = (1 << n) - 1

    @cache
    def visit(z, u):
        m = u.bit_count()
        choices = []
        law = None
        for i in bits(u):
            active = rank[z | i] > rank[z] and rank[z | (u ^ i)] == rank[z | u]
            hit, hit_law = visit(z | i, u ^ i)
            miss, miss_law = visit(z, u ^ i)
            score = (0,) + tuple(h + f + (active << m) for h, f in zip(hit, miss))
            choices.append(score)
            if active:
                candidate = (0,) + tuple(h + f for h, f in zip(hit_law, miss_law))
                assert law is None or law == candidate
                law = candidate
        if law is None:
            law = (1 << m,) + (0,) * m
        opt = tuple(map(max, zip(*choices))) if choices else (0,)
        assert sum(law) == 1 << m
        assert opt == tuple(sum(min(k, t) * mass for t, mass in enumerate(law))
                            for k in range(m + 1))
        return opt, law

    result = visit(0, full)
    assert visit.cache_info().currsize == 3**n
    return result


def check_matroid(n, facets, rates):
    """Check each fair rank value, full-gain characterization and seed bounds."""
    full = (1 << n) - 1
    rank = [max((a & x).bit_count() for a in facets) for x in range(full + 1)]
    seeds = set()
    for f, rate in enumerate(rates):
        u = full ^ f
        total = sum(rank[x] + rank[x | u] for x in subsets(f))
        assert rate == total << u.bit_count()
        free = rank[f] == f.bit_count() and rank[u] == rank[full]
        assert free == (4 * (rate - rates[0]) == f.bit_count() * (2 << n))
        if free:
            seeds.add(f)
    nu = max(map(int.bit_count, seeds))
    assert nu == max(rank[x] + rank[full ^ x] - rank[full] for x in range(full + 1))
    assert rates[-1] - rates[0] <= nu << n
    for f in seeds:
        if not any(f | i in seeds for i in bits(full ^ f)):
            assert 2 * f.bit_count() >= nu
    best, law = adaptive(n, rank)
    assert best[-1] == 2 * (rates[-1] - rates[0])
    # Compare the full law to the Tutte subset expansion at n+1 points.
    distances = [rank[full] + x.bit_count() - 2 * rank[x] for x in range(full + 1)]
    for t in range(n + 1):
        assert sum(mass * t**j for j, mass in enumerate(law)) == sum(
            (2 - t)**d * t**(n - d) for d in distances)
    return best, law


def record_minima(rows, key, n, facets, k, achieved, opt, scale=2):
    if opt > 0:
        witness = Q(achieved, opt), n, k, facets, Q(achieved, scale << n), Q(opt, scale << n)
        rows[key] = min(rows.get(key, witness), witness)


def census():
    results = {}
    minima = {}
    for n in range(7):
        full = (1 << n) - 1
        squares = tables(n)[1]
        for facets, size in families(n):
            v = values(n, facets)
            is_matroid = matroid(facets)
            kind = 'matroid' if is_matroid else 'other'
            rows = results.setdefault((n, kind), Counter())
            rows['classes'] += 1
            rows['labelled'] += size
            assert all(v[f] <= v[f | i] for f in range(full + 1) for i in bits(full ^ f))
            violations = sum(v[a] + v[d] > v[b] + v[c] for a, b, c, d in squares)
            rows['squares'] += len(squares)
            rows['violations'] += violations
            rows['non_submodular'] += bool(violations)
            if is_matroid:
                assert violations == 0
                adaptive_opt, _ = check_matroid(n, facets, v)
                rows['adaptive_states'] += 3**n
            any_loss = forced = False
            for k, _, lo, hi, opt in greedy(n, v):
                assert 0 <= lo <= hi <= opt
                if not violations:
                    assert k**k * lo >= (k**k - (k - 1)**k) * opt
                if is_matroid:
                    assert adaptive_opt[k] >= 2 * opt
                    rows['adaptive_beats_fixed'] += adaptive_opt[k] > 2 * opt
                    record_minima(minima, 'fixed_over_adaptive', n, facets, k,
                                  2 * opt, adaptive_opt[k], scale=4)
                rows['budgets'] += 1
                rows['tie_only_budgets'] += lo < hi == opt
                rows['forced_budgets'] += hi < opt
                any_loss |= lo < opt
                forced |= hi < opt
                record_minima(minima, kind + '_worst_ties', n, facets, k, lo, opt)
                record_minima(minima, kind + '_best_ties', n, facets, k, hi, opt)
            rows['tie_only_classes'] += any_loss and not forced
            rows['forced_classes'] += forced
        assert sum(c['labelled'] for (m, _), c in results.items() if m == n) == (
            1, 2, 5, 19, 167, 7580, 7828353)[n]
    summary = [dict(n=n, kind=kind, **row) for (n, kind), row in sorted(results.items())]
    return dict(census=summary, minima={key:dict(ratio=r, n=n, k=k, facets=f,
                achieved_gain=g, benchmark_gain=o) for key, (r, n, k, f, g, o) in minima.items()})


def matching(rows):
    feasible = {0}
    for row in rows:
        feasible |= {a | i for a in feasible for i in bits(row & ~a)}
    rank = max(map(int.bit_count, feasible))
    return sorted(a for a in feasible if a.bit_count() == rank)


def example(n, rows, k):
    rates = values(n, matching(rows))
    denominator = 2 << n
    path = []
    for t, active, lo, hi, opt in greedy(n, rates):
        path.append(dict(k=t, reachable=len(active), worst=Q(lo, denominator),
                         best=Q(hi, denominator), optimum=Q(opt, denominator)))
        if t == k:
            break
    maximizers = [x for x in tables(n)[0][k] if rates[x] == rates[0] + opt]
    return dict(rows=rows, baseline=Q(rates[0], denominator), path=path,
                maximizers=maximizers, greedy_sets=sorted(active))


def parallel_paths():
    """One choice between two disjoint series pairs with fair link bits."""
    hits = []
    for f in range(16):
        total = 0
        for z in subsets(f):
            # Sum live products over hidden completions before choosing the path.
            total += max(sum((z | x) & p == p for x in subsets(15 ^ f))
                         for p in (3, 12))
        hits.append(Q(total, 16))
    assert hits[1] == hits[5] == hits[9] == Q(3, 8) and hits[13] == Q(7, 16)
    return hits


def examples():
    tie = example(6, (63, 60, 48), 3)
    assert tie['path'][-1]['worst'] == Q(11, 16)
    assert tie['path'][-1]['best'] == tie['path'][-1]['optimum'] == Q(3, 4)
    forced = example(9, (475, 284, 480), 7)
    last = forced['path'][-1]
    assert last['worst'] == last['best'] == Q(333, 256)
    assert last['optimum'] == Q(334, 256)
    star = values(3, (1, 6))
    assert star == [16, 16, 16, 18, 16, 18, 18, 18]
    for n in range(2, 7):
        clique = values(n, bits((1 << n) - 1))
        assert all(v == (2 << n) - (1 << (n - f.bit_count()))
                   for f, v in enumerate(clique[:-1]))
    assert forced['maximizers'] == [253, 254]
    assert forced['greedy_sets'] == sorted(511 ^ a ^ b for a in bits(28) for b in bits(224))
    return dict(tie=tie, forced=forced, star=[Q(v, 16) for v in star],
                parallel_paths=parallel_paths())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print(json.dumps(dict(**census(), examples=examples()), sort_keys=True, default=str))

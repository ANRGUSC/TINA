"""Exact held opportunities under a common clock. Bit 0 is the first input label."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
import json


def prob(s, w, mask):
    return s ** (w & mask).bit_count() * (1 - s) ** (mask & ~w).bit_count()


def prefix(order):
    f = [0]
    for i in order:
        f.append(f[-1] | 1 << i)
    return f


def branches(s, order, w, z, quiet):
    """Yield first visible change index, its probability and posterior survivals."""
    survival = [Q(0)] * len(order)
    v = Q(1)
    f = 0
    for k, i in enumerate(order):
        u = quiet(k, prob(s, w, f))
        if u != 1:
            yield k, v * (1 - u), tuple(survival)
        v *= u
        survival[i] = z[i] / v
        assert 0 <= survival[i] <= 1
        f |= 1 << i
    yield len(order), v, tuple(survival)


def masses(order, survival):
    levels = [Q(1)] + [survival[i] for i in order] + [Q(0)]
    return [x - y for x, y in zip(levels, levels[1:])]


def rates(facets, s, order, z, quiet):
    """Use only maximal feasible sets since every conditional weight is nonnegative."""
    full = (1 << len(order)) - 1
    snapshot = history = live = Q(0)
    for w in range(full + 1):
        def score(survival):
            p = [s + (int(bool(w & 1 << i)) - s) * t for i, t in enumerate(survival)]
            return max(sum(p[i] for i in order if a & 1 << i) for a in facets)
        pi = prob(s, w, full)
        live += pi * max((a & w).bit_count() for a in facets)
        snapshot += pi * score(z)
        for _, mass, survival in branches(s, order, w, z, quiet):
            history += pi * mass * score(survival)
    assert snapshot <= history <= live
    return dict(snapshot=snapshot, history=history, live=live)


def finite(ages, r):
    order = sorted(range(len(ages)), key=ages.__getitem__)
    gaps = [ages[i] - (ages[order[k - 1]] if k else 0) for k, i in enumerate(order)]
    z = [(1 - r) ** a for a in ages]
    return order, z, lambda k, p: (1 - r + r * p) ** gaps[k]


def forward_check(facets, s, ages, r):
    """Enumerate forward mask paths independently of the reverse filter."""
    order, z, quiet = finite(ages, r)
    masks = range(1 << len(ages))
    fs = prefix(order)
    full = fs[-1]
    law = [prob(s, x, full) for x in masks]
    transitions = [[r * law[y] + (1-r) * (x == y) for y in masks] for x in masks]
    obs = [sum(1 << i for i, a in enumerate(ages) if t >= a)
           for t in range(max(ages) + 1)]
    joint = defaultdict(Counter)
    for path in product(masks, repeat=len(obs)):
        mass = law[path[0]]
        for x, y in zip(path, path[1:]):
            mass *= transitions[x][y]
        key = tuple(x & f for x, f in zip(reversed(path), obs))
        joint[key][path[-1]] += mass

    by_branch = Counter()
    optimum = Q(0)
    for history, dist in joint.items():
        w = sum(history[a] & (1 << i) for i, a in enumerate(ages))
        k = next((j for j, i in enumerate(order) if any(
            (history[t] ^ history[t-1]) & fs[j] for t in range((ages[order[j - 1]] if j else 0) + 1, ages[i] + 1)
        )), len(ages))
        total = sum(dist.values())
        by_branch[w, k] += total
        post = next(post for j, _, post in branches(s, order, w, z, quiet) if j == k)
        mix = masses(order, post)
        assert min(mix) >= 0 and sum(mix) == 1
        for x in masks:
            prediction = sum(m * prob(s, x, full ^ f)
                             for m, f in zip(mix, fs) if not (x ^ w) & f)
            assert dist[x] == total * prediction
        optimum += max(sum(p * (a & x).bit_count() for x, p in dist.items()) for a in facets)
    for w in masks:
        for k, mass, _ in branches(s, order, w, z, quiet):
            assert by_branch[w, k] == law[w] * mass
    assert sum(by_branch.values()) == 1
    result = rates(facets, s, order, z, quiet)
    assert optimum == result['history']
    return dict(ages=ages, paths=len(masks)**len(obs), histories=len(joint), **result)


def matroid_check(facets, s, ages, r):
    """Compare augmentation, greedy, telescoping, marginals and exact histories."""
    order, z, quiet = finite(ages, r)
    fs = prefix(order)
    full = fs[-1]
    masks = range(full + 1)
    ranks = [max((x & a).bit_count() for a in facets) for x in masks]
    legal = {x for x in masks if ranks[x] == x.bit_count()}
    for a, b in product(legal, repeat=2):
        if a.bit_count() < b.bit_count():
            assert any((a | 1 << i) in legal for i in order if (b & ~a) & 1 << i)

    value = [Q(0)] * len(masks)
    for w in masks:
        pi = prob(s, w, full)
        greedy = [i for i in order if w & 1 << i]
        greedy += [i for i in reversed(order) if not (w & 1 << i)]
        chosen = 0
        for i in greedy:
            if (chosen | 1 << i) in legal:
                chosen |= 1 << i
        for f in masks:
            b, u = w & f, full ^ f
            value[f] += pi * ((1-s)*ranks[b] + s*ranks[b | u])
            if f in fs:
                assert (chosen & b).bit_count() == ranks[b]
                assert (chosen & (b | u)).bit_count() == ranks[b | u]
    checks = 0
    for i in order:
        bit = 1 << i
        delta = [ranks[x | bit] - ranks[x] for x in masks]
        for f in masks:
            if bit & f:
                continue
            gain = value[f | bit] - value[f]
            others = full ^ f ^ bit
            direct = sum(prob(s, w, full) * (delta[w & f] - delta[(w & f) | others])
                         for w in masks)
            assert gain == s*(1-s)*direct >= 0
            for j in order:
                if (1 << j) & others:
                    g = f | 1 << j
                    assert gain >= value[g | bit] - value[g]
            checks += 1
    held = value[0] + sum(z[i]*(value[fs[k+1]]-value[fs[k]]) for k,i in enumerate(order))
    result = rates(facets, s, order, z, quiet)
    assert held == result['snapshot'] == result['history']
    return dict(marginals=checks, **result)


def star_check():
    """Take x = 1/4, t = x/h^3 so every power in the limit law is rational."""
    x, s = Q(1, 4), Q(1, 3)
    cases = []
    for h in (Q(9, 10), Q(7, 8), Q(4, 5)):
        t = x / h**3
        def quiet(k, p):
            return h ** int(3*(1-p)) if k == 1 else Q(1)
        values = rates((1, 6), s, range(3), (t, x, x), quiet)
        expected = 2*s + s*(1-s)**2 * (2*s*x + ((1-s)*t-s)*h**2)
        assert values['history'] == expected > values['snapshot']
        cases.append(dict(t=t, **values))
    l, m, u = cases
    weight = (m['t']-l['t']) / (u['t']-l['t'])
    excess = m['history'] - ((1-weight)*l['history'] + weight*u['history'])
    assert excess > 0
    return dict(cases=cases, above_chord=excess)


def tests():
    star = forward_check((1, 6), Q(1, 3), (2, 4, 4), Q(1, 3))
    assert star['snapshot'] < star['history']
    # Nonmonotone input order and two distinct observation windows.
    mixed = forward_check((3, 5, 6), Q(2, 5), (3, 1, 2), Q(2, 7))
    assert mixed['snapshot'] == mixed['history']
    # Independent triples in the binary plane. An additional case has a loop.
    fano = [sum(1 << (i-1) for i in abc) for abc in combinations(range(1, 8), 3)
            if abc[0] ^ abc[1] ^ abc[2]]
    return dict(finite=[star, mixed], limit=star_check(),
                fano=matroid_check(fano, Q(1, 2), (2, 1, 3, 1, 4, 2, 4), Q(1, 4)),
                loop=matroid_check((5, 6), Q(2, 3), (2, 3, 1, 2), Q(1, 5)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--facets', type=int, nargs='+', help='decimal bit masks')
    parser.add_argument('--ages', type=int, nargs='+', help='one integer delay per label')
    parser.add_argument('--r', type=Q, default=Q(1, 3))
    parser.add_argument('--s', type=Q, default=Q(1, 3))
    args = parser.parse_args()
    if args.ages is None and args.facets is None:
        result = tests()
    else:
        if not (args.ages and args.facets and min(args.ages) >= 0
                and 0 <= min(args.facets) <= max(args.facets) < 1 << len(args.ages)
                and 0 < args.r < 1 and 0 < args.s < 1):
            parser.error('supply valid facets, nonnegative ages and 0 < r,s < 1')
        result = rates(args.facets, args.s, *finite(args.ages, args.r))
    print(json.dumps(result, default=str, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()

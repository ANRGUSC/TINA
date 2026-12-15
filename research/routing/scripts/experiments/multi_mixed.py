"""Exhaustive matching, circuit and mixed-age checks. Integer probability masses."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, permutations, product
import json


@cache
def bits(x):
    return tuple(1 << j for j in range(x.bit_length()) if (x >> j) & 1)


@cache
def subsets(x):
    return tuple(a for a in range(x + 1) if a & x == a)


def menu(rows):
    m = {0}
    for row in rows:
        m |= {a | i for a in m for i in bits(row & ~a)}
    return frozenset(m)


def families(d):
    full = (1 << d) - 1
    return {menu(rows) for rows in combinations_with_replacement(range(full + 1), 3)
            if rows[0] | rows[1] | rows[2] == full}


def profiles(full, counts):
    # e^-alpha is 1, 1/16 or 0. The two positive-mass layers have
    # respectively d1 or d1+d2 fresh bits, with weights 15 and 1.
    out = []
    for f in subsets(full):
        for m in subsets(full ^ f):
            h = f | m
            out.append((f, h))
            for x in subsets(full):
                seen = 0
                prefixes = {0}
                for group in (f, m, full ^ h):
                    seen |= group & x
                    prefixes.add(seen)
                for group in (full ^ h, m, f):
                    seen |= group & ~x
                    prefixes.add(seen)
                for a in (f, h):
                    assert a & x in prefixes and (a & x) | (full ^ a) in prefixes
                counts['age_and_report_orders'] += 1
    return out


@cache
def brute(full, u, z, num, den):
    # For each possible send set, sum actual hits over every unknown completion.
    law = [(z | t, num**t.bit_count() * (den-num)**(u ^ t).bit_count()) for t in subsets(u)]
    return [sum((x & a).bit_count()*w for x, w in law) for a in subsets(full)]


def layer(full, f, match, rank, num, den, counts):
    u, q = full ^ f, den-num
    i = l = 0
    for z in subsets(f):
        hits = brute(full, u, z, num, den)
        best = max(hits[a] for a in match)
        assert den*best == den**u.bit_count()*(num*rank[z | u] + q*rank[z])
        w = num**z.bit_count() * q**(f ^ z).bit_count()
        i += w * rank[z] * den**u.bit_count()
        l += w * best
        counts['observed_live_sets'] += 1
        counts['completion_actions'] += len(match) * (1 << u.bit_count())
    return i, l


def audit(d, counts):
    full = (1 << d) - 1
    masks = subsets(full)
    pairs = profiles(full, counts)
    for match in families(d):
        counts['menus'] += 1
        rank = [max(a.bit_count() for a in match if not a & ~x) for x in masks]
        circuits = [c for c in masks if c not in match and all(c ^ i in match for i in bits(c))]
        gap = [any((c & ~f).bit_count() >= 2 for c in circuits) for f in masks]
        for order in permutations(bits(full)):
            x = a = 0
            for i in order:
                x |= i
                if a | i in match:
                    a |= i
                assert a.bit_count() == rank[x]
                counts['greedy_prefixes'] += 1
        for s, den in ((1, 3), (1, 2), (2, 3)):
            y = sum(rank[x] * s**x.bit_count() * (den-s)**(full ^ x).bit_count() for x in masks)
            layers = []
            for f in masks:
                i, l = layer(full, f, match, rank, s, den, counts)
                assert i <= l <= y and (l < y) == gap[f]
                counts['fixed_sets'] += 1
                counts['strict_sets'] += int(l < y)
                layers.append((i, l))
            values = [l for i, l in layers]
            for f in masks:
                for g in masks:
                    assert values[f] + values[g] >= values[f | g] + values[f & g]
                    counts['submodular_pairs'] += 1
                for bit in bits(full ^ f):
                    other = full ^ f ^ bit
                    # Does this label raise the observed rank but cease to
                    # do so when every other unobserved label is added?
                    w = sum(s**z.bit_count() * (den-s)**(f ^ z).bit_count()
                            for z in subsets(f) if rank[z | bit] > rank[z]
                            and rank[z | other | bit] == rank[z | other])
                    delta = values[f | bit] - values[f]
                    assert den**2 * delta == s*(den-s)*w*den**(full ^ f).bit_count()
                    counts['marginals'] += 1
            for f, h in pairs:
                i = 15*layers[f][0] + layers[h][0]
                l = 15*layers[f][1] + layers[h][1]
                assert i <= l <= 16*y and (l < 16*y) == gap[f]
                counts['age_profiles'] += 1


def example():
    match = menu((255,)*4)
    rank = [max(a.bit_count() for a in match if not a & ~x) for x in range(256)]
    y = Q(sum(rank), 256)
    a, b = [layer(255, f, match, rank, 1, 2, Counter()) for f in (1, 255)]
    i, l = (Q(15*x + z, 16*256) for x, z in zip(a, b))
    # Directly optimize the ordinary posterior. A visible change on the fast
    # bit makes all slow bits fair. On an unchanged report path their live
    # probabilities are 5/8 or 3/8, according to the old slow reports.
    quiet = sum(max(8*(a & x & 1) + 3*(a & 254).bit_count() + 2*(a & 254 & x).bit_count()
                    for a in match) for x in range(256))
    h = Q(3, 4)*Q(9, 4) + Q(1, 4)*Q(quiet, 8*256)
    assert y == Q(221, 64) and i == Q(701, 1024) <= Q(23*4, 128)
    assert h == l == Q(2381, 1024) <= Q(151*4, 256)
    rho, target = Q(3, 2), Q(5, 2)
    # A permanent basis and a scan of all eight have failure rates 2 and 4.
    mix = (target-2)/(y-2)
    price = 2 + (2*(1-mix) + 4*mix)/target
    assert 0 < mix < 1 and rho < h < target
    assert price == Q(286, 93) < Q(17, 5) < 4-Q(23, 48) <= 4-i/rho
    return dict(Y=y, I=i, L=l, H=h, floor=rho, queue_rate=target, scan_probability=mix,
                queue_price=price, held_price_lower=4-i/rho)


def graph_law(rows, survival, s, reports=None, floor=None):
    """Evaluate the ordered rank increments using only fresh masks and prefixes."""
    d = len(survival)
    full = (1 << d)-1
    if not rows or any(x < 0 or x > full for x in rows) or any(
            not any(i & row for row in rows) for i in bits(full)):
        raise ValueError('Every relay bit must be covered, with no extra bits')
    if not 0 < s < 1 or any(not 0 <= z <= 1 for z in survival):
        raise ValueError('Require 0 < live < 1 and 0 <= survival <= 1')
    if reports is not None and not 0 <= reports <= full:
        raise ValueError('Reported live set has extra bits')
    if floor is not None and floor <= 0:
        raise ValueError('Use a positive floor')
    match = menu(rows)

    @cache
    def rank(x):
        return max(a.bit_count() for a in match if not a & ~x)

    order = sorted(range(d), key=lambda j: -survival[j])
    q, m = 1-s, rank(full)
    previous, cap, info = s*m, s*m, Q(0)
    weights, observed = [], 0
    for j in order:
        observed |= 1 << j
        unknown = full ^ observed
        live, possible = Q(0), Q(0)
        for z in subsets(observed):
            p = s**z.bit_count()*q**(observed ^ z).bit_count()
            live += p*rank(z)
            possible += p*rank(z | unknown)
        value = q*live+s*possible
        gain = value-previous
        assert gain >= 0
        weights.append(dict(relay=j, survival=survival[j], weight=gain,
                            discounted=gain*survival[j]))
        info += s*survival[j]*sum(
            s**x.bit_count()*q**((observed ^ (1 << j)) ^ x).bit_count()
            for x in subsets(observed ^ (1 << j)) if rank(x | (1 << j)) > rank(x))
        cap += gain*survival[j]
        previous = value
    assert s*m <= cap <= previous and cap <= s*m+q*info
    answer = dict(rank=m, Y=previous, H=cap, I=info, weights=weights,
                  strict_rate_gap=cap < previous)
    if floor is not None:
        answer['floor'] = floor
        answer['held_price_lower'] = 2+q/s*(1+max(0, 1-info/floor))
        answer['queue_price_upper_at_H'] = 2+q/s+q/s**2*(cap-s*m)/cap
        answer['certifies_joint_gain'] = (floor < cap < previous
            and answer['queue_price_upper_at_H'] < answer['held_price_lower'])
    if reports is not None:
        live_order = [j for j in order if reports & (1 << j)]
        dead_order = [j for j in reversed(order) if not reports & (1 << j)]
        chosen = 0
        for j in live_order + dead_order:
            if chosen | (1 << j) in match:
                chosen |= 1 << j
        answer['held_relay_mask'] = chosen
    return answer


def main():
    import argparse
    parser = argparse.ArgumentParser(description='Exact mixed-age capacity on small matching graphs')
    parser.add_argument('--graph', type=int, nargs='+', help='neighborhood bit mask for each source')
    parser.add_argument('--survival', type=Q, nargs='+', help='exp(-scaled age) by relay, low bit first')
    parser.add_argument('--live', type=Q, default=Q(1, 2))
    parser.add_argument('--reports', type=int, help='mask of reported live labels')
    parser.add_argument('--floor', type=Q)
    args = parser.parse_args()
    if args.graph is not None or args.survival is not None:
        if not args.graph or not args.survival:
            parser.error('Specify both --graph and --survival')
        try:
            result = graph_law(args.graph, args.survival, args.live, args.reports, args.floor)
        except ValueError as exc:
            parser.error(str(exc))
        print(json.dumps(result, sort_keys=True, indent=2, default=str))
        return
    if args.reports is not None or args.floor is not None or args.live != Q(1, 2):
        parser.error('Specify --graph and --survival for a custom run')
    if not __debug__:
        raise RuntimeError('Enable assertions')
    counts = Counter()
    for d in range(1, 6):
        audit(d, counts)
    expected = example()
    computed = graph_law([255]*4, [Q(1)]+[Q(1, 16)]*7, Q(1, 2), 1, Q(3, 2))
    assert all(computed[k] == expected[k] for k in ('Y', 'H', 'I', 'held_price_lower'))
    assert computed['certifies_joint_gain']
    assert computed['held_relay_mask'].bit_count() == 4 and computed['held_relay_mask'] & 1
    small = graph_law([7, 7], [Q(1), Q(1, 2), Q(0)], Q(1, 2), 1)
    assert small['H'] == Q(21, 16) and small['held_relay_mask'] == 5
    assert [row['weight'] for row in small['weights']] == [Q(1, 4), Q(1, 8), 0]
    print(json.dumps(dict(counts=counts, K48=expected, K23=small), sort_keys=True, default=str))


if __name__ == '__main__':
    main()

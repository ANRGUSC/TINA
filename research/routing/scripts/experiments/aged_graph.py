"""Dated mask reports and weighted matching. Exact finite laws, decimal limit examples.

Graph rows are bitsets of adjacent relays. Mask bit 1<<j is live on relay j.
compressed(weights, ages, p) returns a distribution of posterior vectors.
For the limiting experiment use p=None and scaled Decimal ages.
"""
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
import json


FAIR = (1,)*8
ORIGINAL = (1, 5, 5, 5, 5, 5, 5, 1)
SKEW = (3, 0, 1, 4, 0, 2, 5, 9)


def law(weights, d, number):
    assert len(weights) == 1 << d and min(weights) >= 0 and sum(weights) > 0
    raw = tuple(map(number, weights))
    total = sum(raw)
    return {j: x/total for j, x in enumerate(raw) if x}


def observed(ages, lag):
    return sum(1 << j for j, a in enumerate(ages) if a <= lag)


def compressed(weights, ages, p):
    finite = p is not None
    num = F if finite else D
    one = num(1)
    tol = num(0) if finite else D('1e-35')
    if finite:
        p = F(p)
        assert 0 <= p <= 1 and all(isinstance(t, int) and t > 0 for t in ages)
    else:
        ages = tuple(map(D, ages))
        assert min(ages) >= 0
    d = len(ages)
    mu = law(weights, d, num)
    states = {(m, tuple(num(m >> j & 1) for j in range(d))): prob
              for m, prob in mu.items()}
    dates = sorted(set(ages) | {0}, reverse=True)
    for a, b in zip(dates, dates[1:]):
        n, O = a-b, observed(ages, b)
        by_view = Counter()
        for mask, prob in mu.items():
            by_view[mask & O] += prob
        cond = {z: tuple(sum((v for m, v in mu.items() if m & O == z and m >> j & 1),
                             num(0))/mass for j in range(d))
                for z, mass in by_view.items()}

        def unchanged(mass):
            if len(by_view) == 1:
                return one
            if finite:
                return (p+(1-p)*mass)**n
            return (-n*(1-mass)).exp()

        copy = p**n if finite else (-n).exp()
        nxt = Counter()
        for (previous, prior), wt in states.items():
            x = previous & O
            silent = unchanged(by_view[x])
            assert copy <= silent+tol
            if silent:
                k = copy/silent
                post = tuple(k*y+(1-k)*z for y, z in zip(prior, cond[x]))
                nxt[x, post] += wt*silent
            for z, mass in by_view.items():
                changed = (1-copy)*mass + (copy-silent if x == z else 0)
                assert changed >= -tol
                if changed > 0 and len(by_view) > 1:
                    nxt[z, cond[z]] += wt*changed
        states = nxt
    out = Counter()
    for (_, post), wt in states.items():
        out[post] += wt
    assert abs(sum(out.values())-1) <= tol
    return out


def words(weights, ages, p):
    """Bayesian recursion on every visible word, carrying the full hidden law."""
    d = len(ages)
    mu = law(weights, d, F)
    branches = [{m: v} for m, v in mu.items()]
    for lag in reversed(range(max(ages))):
        O = observed(ages, lag)
        children = []
        for joint in branches:
            mass = sum(joint.values())
            groups = {}
            for m, v in mu.items():
                prob = p*joint.get(m, 0)+(1-p)*v*mass
                if prob:
                    groups.setdefault(m & O, {})[m] = prob
            children.extend(groups.values())
        branches = children
    result = Counter()
    for joint in branches:
        prob = sum(joint.values())
        post = tuple(sum(v for m, v in joint.items() if m >> j & 1)/prob
                     for j in range(d))
        result[post] += prob
    return result, len(branches)


def support(dist, graph, w):
    """Maximize sum_i w_i*posterior[assigned i] over partial matchings."""
    assert len(graph) == len(w) and min(w) >= 0
    total = 0
    for post, mass in dist.items():
        best = {0: 0}
        for row, weight in zip(graph, w):
            assert 0 <= row < 1 << len(post)
            nxt = best.copy()
            for used, value in best.items():
                for j, marginal in enumerate(post):
                    bit = 1 << j
                    if row & bit and not used & bit:
                        nxt[used | bit] = max(nxt.get(used | bit, 0),
                                              value+weight*marginal)
            best = nxt
        total += mass*max(best.values())
    return total


def direct(dist, graph, w):
    d = len(next(iter(dist)))
    menus = [[None]+[j for j in range(d) if row >> j & 1] for row in graph]
    actions = [a for a in product(*menus)
               if len(set(a)-{None}) == sum(t is not None for t in a)]
    return sum(mass*max(sum(x*post[t] for t, x in zip(a, w) if t is not None)
                        for a in actions) for post, mass in dist.items())


def check():
    cases = histories = tests = 0
    samples = {}
    for label, weights in [('fair', FAIR), ('original', ORIGINAL), ('skew', SKEW)]:
        for ages, p in product([(1, 1, 1), (1, 1, 4), (1, 4, 4), (4, 4, 4),
                                (1, 3, 4), (4, 2, 1)], map(F, [0, '1/2', '4/5', 1])):
            fast = compressed(weights, ages, p)
            slow, count = words(weights, ages, p)
            assert slow == fast
            cases += 1
            histories += count
            for graph, w in [((7, 7), (1, 1)), ((3, 6), (3, 5)), ((5, 1, 6), (2, 0, 1))]:
                value = support(fast, graph, w)
                assert value == direct(slow, graph, w)
                tests += 1
                if ages == (1, 3, 4) and p == F(4, 5) and graph == (7, 7):
                    samples[label] = value
    return dict(experiments=cases, report_words=histories, matching_tests=tests,
                K23_ages_134_copy_four_fifths=samples)


def limit_table(precision):
    with localcontext() as ctx:
        ctx.prec = precision
        ans = {}
        for label, weights in [('fair', FAIR), ('original', ORIGINAL)]:
            mu = law(weights, 3, D)
            full = sum(v*min(2, m.bit_count()) for m, v in mu.items())
            both = sum(v for m, v in mu.items() if m & 3 == 3)
            rates = {}
            for name in ('0', '0.5', '1', 'Infinity'):
                x = D(name)
                t = (-x).exp()
                expected = (full, D('1.5')-both+t*mu[3], 1+t*(full-1))
                values = []
                for ages, closed in zip([(0, 0, x), (0, x, x), (x, x, x)], expected):
                    dist = compressed(weights, ages, None)
                    total = support(dist, (7, 7), (1, 1))
                    assert abs(total-closed) < D('1e-35')
                    values.append(format(total, '.12f'))
                rates[name] = values
            ans[label] = rates
        return ans


if __name__ == '__main__':
    table = limit_table(60)
    assert table == limit_table(90)
    print(json.dumps(dict(finite=check(), columns=['1,1,d', '1,d,d', 'd,d,d'],
                          limiting_total_per_slot=table),
                     indent=2, sort_keys=True, default=str))

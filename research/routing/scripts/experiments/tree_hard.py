"""Exact tests of the conflict-graph results in tree-hard.md. Python 3.10+."""
from bisect import bisect_right
from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import comb, lcm, prod


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask -= b


def subsets(mask):
    x = mask
    while x:
        yield x
        x = (x - 1) & mask
    yield 0


def graph(n, edges):
    g = [0] * n
    for i, j in edges:
        g[i] |= 1 << j
        g[j] |= 1 << i
    return g


def actions(g, bag):
    return [s for s in subsets(bag) if all(g[i] & s == 0 for i in bits(s))]


def graphs(n, possible):
    possible = list(possible)
    for x in range(1 << len(possible)):
        yield graph(n, [possible[i] for i in bits(x)])


def check_pairs():
    """Compare common maximizers, rank witnesses and shortest paths independently."""
    graphs_seen = pairs = stale_sets = losses = 0
    for n in range(1, 6):
        all_bits = (1 << n) - 1
        masks = range(1 << n)
        for g in graphs(n, combinations(range(n), 2)):
            graphs_seen += 1
            menu = actions(g, all_bits)
            rank, winners = [], []
            for s in masks:
                scores = [(s & a).bit_count() for a in menu]
                rank.append(max(scores))
                winners.append(sum(1 << j for j, v in enumerate(scores) if v == rank[-1]))
            components = set()
            for i in range(n):
                path, queue = {i: 1 << i}, deque([i])
                while queue:
                    u = queue.popleft()
                    for v in bits(g[u]):
                        if v not in path:
                            path[v] = path[u] | (1 << v)
                            queue.append(v)
                components.add(sum(1 << v for v in path))
                for j in range(i + 1, n):
                    pairs += 1
                    a, b = 1 << i, 1 << j
                    delta = {s: rank[s | a | b] + rank[s] - rank[s | a] - rank[s | b]
                             for s in subsets(all_bits ^ a ^ b)}
                    assert any(delta.values()) == (j in path)
                    if j in path:
                        assert delta[path[j] ^ a ^ b] == (-1)**(path[j].bit_count()-1)
            for stale in masks:
                stale_sets += 1
                common = {}
                for s in masks:
                    cell = s & ~stale
                    common[cell] = common.get(cell, -1) & winners[s]
                free = all(common.values())
                assert free == all((stale & c).bit_count() <= 1 for c in components)
                losses += int(not free)
    return dict(graphs=graphs_seen, pairs=pairs, stale_sets=stale_sets, strict=losses)


def check_complements():
    count = 0
    for b in graphs(6, product(range(3), range(3, 6))):
        if 0 in b:
            continue
        g = [63 ^ x ^ (1 << i) for i, x in enumerate(b)]
        menu = actions(g, 63)
        h = Q(sum(max(a.bit_count() + 2*(a & x).bit_count() for a in menu)
                  for x in range(64)), 4 * 64)
        assert (Q(3, 2)-h)*128-1 == len(actions(b, 63))
        count += 1
    return count


def law(s, z=Q(1, 2)):
    """Two (mass, posterior weight) pairs for independent reported bits."""
    assert 0 < s < 1 and 0 <= z <= 1
    return ((1-s, s*(1-z)), (s, s*(1-z)+z))


def expected(g, bags, laws, eps=None):
    """Bag vectors indexed by independent choices. Parents precede children."""
    child = [[] for _ in bags]
    seen = 0
    for t, (bag, parent) in enumerate(bags):
        if t:
            assert 0 <= parent < t and bag & seen == bag & bags[parent][0]
            child[parent].append(t)
        seen |= bag
    assert seen == (1 << len(g))-1
    assert all(any(b & (1 << i) and b & (1 << j) for b, _ in bags)
               for i, adj in enumerate(g) for j in bits(adj))
    # Integer masses and unrounded scores keep the exhaustive queries small.
    denominators = [lcm(*(p.denominator for p, _ in dist)) for dist in laws]
    scale = lcm(*(w.denominator for dist in laws for _, w in dist))
    laws = [[(int(d*p), int(scale*w)) for p, w in dist]
            for dist, d in zip(laws, denominators)]
    grid = [0, min(w for dist in laws for _, w in dist if w > 0)]
    if eps:
        while grid[-1] < len(g)*scale:
            grid.append(grid[-1] * (1 + eps/len(bags)))

    def rounded(x):
        return grid[bisect_right(grid, x)-1] if eps else x

    tables = {}
    for t in reversed(range(len(bags))):
        bag, parent = bags[t]
        local = list(bits(bag & ~(bags[parent][0] if t else 0)))
        choices = actions(g, bag)
        table = defaultdict(int)
        for row in product(*(laws[i] for i in local)):
            key = tuple(sum(w for i, (_, w) in zip(local, row) if s >> i & 1)
                        for s in choices)
            table[key] += prod(p for p, _ in row)
        for c in child[t]:
            subchoices, data = tables.pop(c)
            shared = bag & bags[c][0]
            match = [[k for k, s in enumerate(subchoices) if (s ^ x) & shared == 0]
                     for x in choices]
            continuation = defaultdict(int)
            for vec, mass in data.items():
                continuation[tuple(max(vec[k] for k in ids) for ids in match)] += mass
            merged = defaultdict(int)
            for v, p in table.items():
                for u, q in continuation.items():
                    merged[tuple(rounded(a+b) for a, b in zip(v, u))] += p*q
            table = merged
        tables[t] = choices, table
    assert sum(table.values()) == prod(denominators)
    return Q(sum(p*max(v) for v, p in table.items()), scale*prod(denominators))


def check_dp():
    """Full enumeration including the law biased by total posterior weight."""
    out = []
    for n in range(4, 8):
        cycle = graph(n, [(i, (i+1) % n) for i in range(n)])
        bags = [(1 | (3 << i), i-2) for i in range(1, n-1)]
        priors = [Q(i+1, n+1) for i in range(n)]
        laws = [law(s, Q(i, n-1)) for i, s in enumerate(priors)]
        menu = [list(bits(a)) for a in actions(cycle, (1 << n)-1)]
        h, tilted, mass = Q(), Q(), Q()
        for row in product(*laws):
            p = prod(q for q, _ in row)
            w = [x for _, x in row]
            m = max(sum(w[i] for i in a) for a in menu)
            h += p*m
            q = sum(priors[i]/sum(priors) * row[i][0]*w[i]/priors[i] *
                    prod(r for j, (r, _) in enumerate(row) if j != i) for i in range(n))
            mass += q
            if q:
                tilted += q*sum(priors)*m/sum(w)
        assert mass == 1 and tilted == h == expected(cycle, bags, laws)
        eps = Q(1, 5)
        lower = expected(cycle, bags, laws, eps)
        assert (1-eps)*h <= lower <= h
        out.append(dict(n=n, exact=h, lower_ratio_per_mille=int(1000*lower/h)))
    return out


def interpolate(points):
    """Coefficients, constant first, by Lagrange interpolation."""
    answer = [Q()] * len(points)
    for x, value in points:
        coeff = [value]
        for y, _ in points:
            if x != y:
                coeff = [(a-y*b)/(x-y) for a, b in zip([0]+coeff, coeff+[0])]
        answer = [a+b for a, b in zip(answer, coeff)]
    return answer


def bipartite_query(g, a, u, v, t):
    """Query on the actual expanded graph, with every report aged one."""
    n = len(g)
    left = (1 << a)-1
    adj = g[:] + [left]*t
    for i in range(a):
        adj[i] |= ((1 << t)-1) << n
    bags = [(left, -1)] + [(left | (1 << j), 0) for j in range(a, n+t)]
    owners = [0]*a + list(range(1, 1+n+t-a))

    def pendant(i):
        j = len(adj)
        adj.append(1 << i)
        adj[i] |= 1 << j
        owners.append(len(bags))
        bags.append(((1 << i) | (1 << j), owners[i]))

    for i in range(n):
        for _ in range(u if i < a else v):
            pendant(i)
    size = len(adj)
    for i in range(size):
        pendant(i)
    h = expected(adj, bags, [law(Q(1, 2))]*len(adj))
    # Peel the final leaves, then the u,v leaves and active original right side.
    p = Q(1, 4)
    return 2*h-size-p*(a*u+(n-a)*v)-(n-a)*p*(1-p)**v


def recover_bipartite(g, a):
    """Recover the independent set count by three polynomial inversions."""
    b, p = len(g)-a, Q(1, 4)
    by_size = [[] for _ in range(a+1)]
    for u in range(a+1):
        x = p*(1-p)**u
        rights = [[] for _ in range(a+1)]
        for v in range(b+1):
            y = p*(1-p)**v
            f = []
            for t in range(a+1):
                m = bipartite_query(g, a, u, v, t)
                f.append((m-sum(comb(t, j)*p**j*(1-p)**(t-j)*f[j]
                                for j in range(t)))/p**t)
            f = [f[0]] + f + [Q(a+1)]
            for k in range(a+1):
                rights[k].append((y, f[k+2]-2*f[k+1]+f[k]))
        for k in range(a+1):
            at_half = sum(c*Q(1, 2)**i for i, c in enumerate(interpolate(rights[k])))
            by_size[k].append((x/(1-x), at_half/(1-x)**a))
    return (1 << b)*sum(interpolate(points)[k] for k, points in enumerate(by_size))


def check_bipartite():
    count = 0
    for b in graphs(4, product(range(2), range(2, 4))):
        assert recover_bipartite(b, 2) == len(actions(b, 15))
        count += 1
    return dict(graphs=count, oracle_calls=count*27)


def encode(n, edges):
    """One base-four digit per edge, plus one per pair of complementary items."""
    k = n + len(edges)
    weights = []
    for i in range(k):
        tag = 4**(len(edges)+i)
        value = sum(4**j for j, e in enumerate(edges) if i in e or i == n+j)
        weights.extend([tag, tag+value])
    return weights, (4**(len(edges)+k)-1)//3, k


def diameter_four(weights, target, k):
    """Recover the count using only equal ages and r = 1/2 on a tree."""
    n = len(weights)
    d = 4*(n+1)
    edges = [(0, 1)]
    bags = [(3, -1)]
    for i in range(2, 2*n+2, 2):
        edges.extend([(0, i), (i, i+1)])
        bags.extend([(1 | (1 << i), 0), (3 << i, len(bags))])
    tree = graph(2*n+2, edges)
    points = []
    for u in range(1, 2*n+2):
        step = Q(u, (2*n+2)*(sum(weights)+1))
        delta = [(1 + step*w)/d for w in weights]
        vals = []
        for j in [-1, 0, 1]:
            t = (k+step*(target+j))/d
            laws = [law(s) for x in [t]+delta for s in (x, 1-x)]
            h = expected(tree, bags, laws)
            vals.append((h - (1-t) - sum(1-x+x**3 for x in delta))/t**2)
        points.append((step, (vals[2]-2*vals[1]+vals[0])*d/step))
    p = Q(1, d*d)
    return interpolate(points)[0]/(p**k*(1-p)**(n-k))


def star(weights, target, k):
    """A common prior, with only the independent redraw rates varying."""
    n = len(weights)
    s = Q(1, 2*n)
    h = s/(1+sum(weights))
    base = s*(n-h*sum(weights))
    tree = graph(n+1, [(0, i) for i in range(1, n+1)])
    bags = [(1, -1)] + [(1 | (1 << i), 0) for i in range(1, n+1)]
    vals = []
    for j in [-1, 0, 1]:
        z = (base+h*(target+j)-s)/(1-s)
        laws = [law(s, z)] + [law(s, h*w) for w in weights]
        vals.append(expected(tree, bags, laws))
    return (vals[2]-2*vals[1]+vals[0])/(s*h*s**k*(1-s)**(n-k))


def check_trees():
    n, edges = 2, [(0, 1)]
    weights, target, k = encode(n, edges)
    winners = [x for x in range(1 << len(weights))
               if sum(weights[i] for i in bits(x)) == target]
    assert all(x.bit_count() == k for x in winners)
    count = diameter_four(weights, target, k)
    assert count == len(winners) == len(actions(graph(n, edges), (1 << n)-1))
    assert star(weights, target, k) == count
    return dict(items=len(weights), vertices=2*len(weights)+2,
                oracle_calls=3*(2*len(weights)+1), star_calls=3, recovered=int(count))


if __name__ == "__main__":
    print(json.dumps(dict(pairs=check_pairs(), complement_cases=check_complements(),
                          bipartite=check_bipartite(), tree=check_trees(),
                          cycles=check_dp()), indent=2, default=str))

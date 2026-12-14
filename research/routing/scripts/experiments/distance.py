#!/usr/bin/env python3
"""Replay pressure events first. Check independent distance and order predictions."""
from collections import namedtuple
from heapq import heapify, heappop, heappush
from itertools import product
from math import inf
import json


Run = namedtuple('Run', 'peak rest released hops')


def replay(caps, edges, ports, source=0):
    """Serial in-place scans from empty. No distances or endpoint predictions."""
    q = [0] * len(caps)
    admitted = released = hops = 0
    for live in (False, True):
        changed = True
        while changed:
            changed = False
            if not live and q[source] < caps[source]:
                q[source] += 1
                admitted += 1
                changed = True
            for u, v, h in edges:
                if q[v] < caps[v] and q[u] > q[v] + h:
                    q[u] -= 1
                    q[v] += 1
                    hops += 1
                    changed = True
            if live:
                for u, t in ports:
                    if q[u] > t:
                        q[u] -= 1
                        released += 1
                        changed = True
        if not live:
            peak = tuple(q)
            assert peak[source] == caps[source] and sum(peak) == admitted
    assert sum(q) + released == admitted
    return Run(peak, tuple(q), released, hops)


def through(n, edges, ports, source=0):
    """Dijkstra on the forward graph and on the transpose with outlet seeds."""
    def shortest(arcs, seeds):
        adj = [[] for _ in range(n)]
        for u, v, h in arcs:
            adj[u].append((v, h))
        heap = list(seeds)
        heapify(heap)
        result = [inf] * n
        while heap:
            d, u = heappop(heap)
            if result[u] <= d:
                continue
            result[u] = d
            for v, h in adj[u]:
                if d + h < result[v]:
                    heappush(heap, (d + h, v))
        return result

    start = shortest(edges, [(0, source)])
    tail = shortest(((v,u,h) for u,v,h in edges), ((t,u) for u,t in ports))
    return start, [a+b for a,b in zip(start, tail)]


def uniform(n, edges, ports, capacities, counts, source=0):
    start, via = through(n, edges, ports, source)
    counts['networks'] += 1
    counts['unreachable_terms'] += via.count(inf)
    previous, totals = None, []
    for c in capacities:
        run = replay((c,) * n, edges, ports, source)
        expected = tuple(max(0, c - d) for d in via)
        assert run.peak == tuple(max(0, c - d) for d in start)
        assert tuple(a - b for a,b in zip(run.peak, run.rest)) == expected
        assert run.released == sum(expected), (edges, ports, c, run)
        counts['replays'] += 1
        counts['unit_events'] += sum(run.peak) + run.hops + run.released
        if previous is not None:
            assert previous + 1 == c
            assert run.released - totals[-1] == sum(d <= previous for d in via)
            counts['marginals'] += 1
            counts['marginals_at_a_tie'] += previous in via
        previous = c
        totals.append(run.released)
    return totals


def stats():
    return dict(networks=0, replays=0, marginals=0, marginals_at_a_tie=0,
                unreachable_terms=0, unit_events=0)


def network(n, weights, thresholds):
    pairs = ((u,v) for u in range(n) for v in range(n) if u != v)
    edges = tuple((u,v,h) for (u,v),h in zip(pairs, weights) if h is not None)
    ports = tuple((u,t) for u,t in enumerate(thresholds) if t is not None)
    return edges, ports


def exhaustive_uniform():
    counts = stats()
    for weights in product((None, 1, 2), repeat=6):
        for thresholds in product((None, 0, 1), repeat=3):
            edges, ports = network(3, weights, thresholds)
            uniform(3, edges, ports, range(7), counts)
    return counts


def heterogeneous(n, capacity_limit, gaps, thresholds):
    """Require the drop vector to be monotone along every grid improvement."""
    axes = [range(capacity_limit+1)] * n + [gaps] * (n*(n-1)) + [thresholds] * n
    seen = {}
    tests = {k: dict(comparisons=0, strict=0, max_gain=0)
             for k in ('capacity', 'add_edge', 'reduce_gap', 'add_exit', 'reduce_threshold')}
    for key in product(*(range(len(axis)) for axis in axes)):
        values = tuple(axis[i] for axis,i in zip(axes,key))
        edges, ports = network(n, values[n:n*n], values[n*n:])
        r = replay(values[:n], edges, ports)
        drop = tuple(a-b for a,b in zip(r.peak,r.rest))
        assert sum(drop) == r.released and min(drop) >= 0
        for j, rank in enumerate(key):
            if not rank:
                continue
            # Consecutive capacity or price ranks, plus every new arc price.
            predecessors = (rank-1, 0) if j >= n and rank > 1 else (rank-1,)
            for k in predecessors:
                if j < n:
                    name = 'capacity'
                elif j < n*n:
                    name = 'add_edge' if k == 0 else 'reduce_gap'
                else:
                    name = 'add_exit' if k == 0 else 'reduce_threshold'
                old = seen[key[:j] + (k,) + key[j+1:]]
                assert all(a <= b for a,b in zip(old,drop)), (key, j, old, drop)
                gain = r.released - sum(old)
                t = tests[name]
                t['comparisons'] += 1
                t['strict'] += gain > 0
                t['max_gain'] = max(t['max_gain'], gain)
        seen[key] = drop
    return dict(replays=len(seen), comparisons=sum(t['comparisons'] for t in tests.values()),
                by_change=tests)


def simple_through(n, edges, ports, source=0):
    """Enumerate simple source-to-exit paths through each vertex, on small graphs."""
    best = [inf] * n

    def walk(path, cost):
        for v,t in ports:
            if v == path[-1]:
                for u in path:
                    best[u] = min(best[u], cost+t)
        for u,v,h in edges:
            if u == path[-1] and v not in path:
                walk(path + [v], cost+h)

    walk([source], 0)
    return best


def examples():
    counts = stats()
    edges = ((0,1,1), (1,2,1), (1,3,1), (3,1,1))
    ports = ((2,0),)
    _, via = through(4, edges, ports)
    simple = simple_through(4, edges, ports)
    assert via == [2,2,2,4] and simple == [2,2,2,inf]
    totals = uniform(4, edges, ports, range(7), counts)
    r = replay((5,)*4, edges, ports)
    estimate = sum(max(0, 5-d) for d in simple)
    assert r.released == 10 and estimate == 9 and totals[5]-totals[4] == 4
    branch = dict(edges=edges, ports=ports, walk_costs=via, simple_costs=[None if d == inf else d for d in simple],
                  W_at_0_to_6=totals, run_at_5=r._asdict(), simple_estimate_at_5=estimate)

    # A full binary tree has arcs in both directions. Only the root has a
    # direct arc to the last queue, the sole exit. Each leaf needs a return.
    last = 511
    tree = tuple(e for v in range(1,last)
                 for e in (((v-1)//2,v,1), (v,(v-1)//2,1))) + ((0,last,1),)
    outlet = ((last,0),)
    totals = uniform(last+1, tree, outlet, range(17,20), counts)
    reverse = replay((18,)*(last+1), tree[::-1], outlet)
    assert totals[1] == reverse.released and totals[1]-totals[0] == last+1
    simple = simple_through(last+1, tree, outlet)
    estimate = sum(max(0, 18-d) for d in simple)
    assert simple.count(inf) == last-1 and estimate == 34
    large = dict(vertices=last+1, arcs=len(tree), W_at_17_to_19=totals,
                 simple_estimate_at_18=estimate, reverse_scan_at_18=reverse.released)

    # Weighted, cyclic, parallel and disconnected, with source away from zero.
    ring = tuple((u,(u+k)%97,h) for u in range(97)
                 for k,h in ((1,1+u%3), (9,2), (-5,3))) + ((32,33,1),(7,7,1),(97,98,1))
    ports = ((8,3), (8,1), (62,2), (98,0))
    totals = uniform(100, ring, ports, range(21), counts, source=43)
    weighted = dict(vertices=100, arcs=len(ring), W_at_0_to_20=totals)
    return dict(side_branch=branch, return_tree=large, weighted_ring=weighted, uniform_checks=counts)


def one_slot():
    edges, ports = ((0,1,1),), ((1,1),)
    points = list(range(3,129)) + [1024, 65536]
    sample = []
    for n in points:
        before = replay((n,1), edges, ports)
        after = replay((n,2), edges, ports)
        assert before.peak == before.rest == (n,1) and before.released == 0
        assert after.peak == (n,2) and after.rest == (2,1) and after.released == n-1
        if n in (3,10,1024,65536):
            sample.append(dict(N=n, released_before=before.released, released_after=after.released))
    curve = [replay((10,k), edges, ports).released for k in range(11)]
    gains = [b-a for a,b in zip(curve,curve[1:])]
    assert gains[:3] == [0,9,1]
    _, via = through(2, edges, ports)
    naive = [sum(max(0, c-d) for c,d in zip((10,k),via)) for k in (1,2)]
    assert curve[1] < naive[0] == naive[1] < curve[2]
    return dict(N_values=len(points), cases=sample, W_second_capacity_0_to_10_at_N_10=curve,
                gains=gains, local_capacity_substitution_at_1_and_2=naive)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable checks.')
    report = dict(uniform=exhaustive_uniform(),
                  heterogeneous_two=heterogeneous(2,5,(None,4,3,2,1),(None,4,3,2,1,0)),
                  heterogeneous_three=heterogeneous(3,4,(None,1),(None,0)),
                  examples=examples(), one_slot=one_slot())
    print(json.dumps(report, allow_nan=False, indent=2, sort_keys=True))

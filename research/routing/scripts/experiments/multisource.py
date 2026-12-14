"""Exhaustive multi-source admission checks. Python 3.10+, no project imports."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import prod
import json


def demands(n, budget, prefix=()):
    if not n:
        yield prefix
        return
    for k in range(budget + 1):
        yield from demands(n - 1, budget - k, prefix + (k,))


class Box:
    def __init__(self, cap):
        self.cap, self.n = cap, len(cap)
        self.nodes = range(self.n)
        self.perms = tuple(permutations(self.nodes))
        self.q = list(product(*(range(c + 1) for c in cap)))
        self.ids = range(len(self.q))
        stride = [prod(a + 1 for a in cap[i+1:]) for i in self.nodes]
        self.stride = stride
        self.mass = list(map(sum, self.q))
        self.order = sorted(self.ids, key=lambda z: (
            -self.mass[z], sum(a*a for a in self.q[z])))
        self.offer = [[z + stride[i] if q[i] < cap[i] else None
                       for i in self.nodes] for z, q in enumerate(self.q)]
        # A bitset of vectors uses bit number sum_i d_i (M+1)^i.
        # One accepted offer is a left shift. Total admissions cannot exceed M.
        M = sum(cap)
        self.unit = [(M + 1)**i for i in self.nodes]
        self.subsets = [tuple(i for i in self.nodes if s & 1 << i)
                        for s in range(1 << self.n)]
        self.limits = [[0]*(M + 1) for _ in self.subsets]
        for d in demands(self.n, M):
            bit = 1 << sum(a*b for a, b in zip(d, self.unit))
            for subset, row in zip(self.subsets, self.limits):
                row[sum(d[i] for i in subset)] |= bit
        for row in self.limits:
            for k in range(M):
                row[k + 1] |= row[k]

    def cones(self, edges):
        profiles = [[0] * self.n]
        for i in self.nodes:
            e = [0] * self.n
            e[i] = self.cap[i]
            while True:
                old = e.copy()
                for u, v, h in edges:
                    e[v] = max(e[v], min(self.cap[v], e[u] - h))
                if old == e:
                    break
            profiles.append(e)
        return [tuple(max(profiles[i+1][v] for i in subset) for v in self.nodes)
                if subset else tuple(profiles[0]) for subset in self.subsets]

    def event_search(self, edges):
        """Backward induction on actual actions, without rank-based pruning."""
        free = [0] * len(self.q)
        strict, adaptive = free.copy(), free.copy()
        # Maximal endpoints with only one source enabled, all interleavings.
        saturated = [[0] * self.n for _ in self.q]
        stable = []
        for z in self.order:
            q = self.q[z]
            move = [z - self.stride[u] + self.stride[v] for u, v, h in edges
                    if q[v] < self.cap[v] and q[u] > q[v] + h]
            if not move:
                stable.append(z)
            free[z] = 1  # stop, even without relaxing
            adaptive[z] = -1 if move else 1
            strict[z] = 0 if move else 1
            for w in move:
                assert free[w]  # mass unchanged and energy decreases
                free[z] |= free[w]
                strict[z] |= strict[w]
                adaptive[z] &= adaptive[w]  # adversary chooses the next hop
            for i, w in enumerate(self.offer[z]):
                ends = 0
                for target in move:
                    ends |= saturated[target][i]
                if w is not None:
                    ends |= saturated[w][i]
                    free[z] |= free[w] << self.unit[i]
                    if not move:
                        strict[z] |= strict[w] << self.unit[i]
                        adaptive[z] |= adaptive[w] << self.unit[i]
                saturated[z][i] = ends or (1 << z)
        return stable, free, strict, adaptive, saturated

    def check(self, edges, totals):
        stable, free, strict, adaptive, sat = self.event_search(edges)
        cones = self.cones(edges)
        totals["graphs"] += 1
        totals["occupancies"] += len(self.q)
        totals["stable_starts"] += len(stable)
        totals["priority_orders"] += len(stable) * len(self.perms)
        for z in stable:
            x = self.q[z]
            rank = [sum(max(a, b) - a for a, b in zip(x, cone)) for cone in cones]
            theory = self.limits[0][0]
            for row, bound in zip(self.limits, rank):
                theory &= row[bound]
            assert free[z] & ~theory == 0, ("upper", self.cap, edges, x)
            assert free[z] == theory, ("unattainable", self.cap, edges, x)
            assert strict[z] == theory, ("forced relaxation", self.cap, edges, x)
            assert adaptive[z] == theory, ("adversarial hops", self.cap, edges, x)
            totals["integer_vectors"] += theory.bit_count()
            # Check all maximal phase schedules, not just existence of an optimum.
            for order in self.perms:
                now, mask, code = z, 0, 0
                for source in order:
                    mask |= 1 << source
                    ends = sat[now][source]
                    assert ends.bit_count() == 1
                    nxt = ends.bit_length() - 1
                    code += (self.mass[nxt] - self.mass[now]) * self.unit[source]
                    now = nxt
                    assert self.mass[now] - self.mass[z] == rank[mask]
                    assert adaptive[z] & (1 << code)
        return stable


def exhaustive(n, limit, canonical=False):
    total = Counter()
    for cap in combinations_with_replacement(range(limit+1), n):
        box = Box(cap)
        arcs = [(i, j) for i in box.nodes for j in box.nodes
                if i != j and cap[i] > 1 and cap[j] > 0]
        # For four vertices, also identify renamings of equal-capacity vertices.
        transforms = []
        if canonical:
            for pi in box.perms:
                if tuple(cap[i] for i in pi) == cap:
                    transforms.append([arcs.index((pi[i], pi[j])) for i, j in arcs])
        # A zero code means absent. Larger penalties can never fire.
        for weights in product(*(range(cap[i]) for i, j in arcs)):
            total["before_renaming"] += 1
            if any(tuple(weights[k] for k in t) < weights for t in transforms):
                continue
            edges = tuple((i, j, h) for (i, j), h in zip(arcs, weights) if h)
            box.check(edges, total)
    return total


def examples():
    totals = Counter()
    for cap, edges in (
        ((3, 2, 1, 1), ((0,2,1), (0,3,1), (1,2,1), (1,3,1))),
        ((4, 3, 2, 2), ((0,1,1), (0,2,2), (1,3,1), (2,3,1), (3,0,1))),
        ((3, 3, 3, 2), ((0,1,1), (0,2,1), (1,3,1), (2,3,1), (3,1,1))),
        ((5, 2, 3, 1), ((0,1,1), (0,2,2), (1,3,1), (2,3,1))),
    ):
        Box(cap).check(edges, totals)
    return totals


def fork():
    """Independent explicit search with a specified word of offers."""
    cap, edges = (2, 1, 1), ((0, 1, 1), (0, 2, 1))

    def schedule(word, strict):
        pending = [((0, 0, 0), 0)]
        ends = set()
        while pending:
            q, t = pending.pop()
            moving = False
            for u, v, h in edges:
                if q[u] > q[v] + h and q[v] < cap[v]:
                    r = list(q)
                    r[u] -= 1
                    r[v] += 1
                    pending.append((tuple(r), t))
                    moving = True
            if strict and moving:
                continue
            if t < len(word) and q[word[t]] < cap[word[t]]:
                r = list(q)
                r[word[t]] += 1
                pending.append((tuple(r), t+1))
            elif not moving:
                ends.add((t, q))
        return sorted(ends)

    fail = schedule((0, 0, 1), True)
    safe = schedule((1, 0, 0), True)
    forced = schedule((0, 0, 1, 2), True)
    free = schedule((0, 0, 1, 2), False)
    assert [n for n, q in fail] == [2, 3] and safe == [(3, (1, 1, 1))]
    assert max(n for n, q in forced) == 3 and max(n for n, q in free) == 4
    reordered = schedule((1, 2, 0, 0), True)
    assert reordered == [(4, cap)]
    return dict(cap=cap, edges=edges, strict_001=fail, strict_100=safe,
                strict_0012=forced, free_0012=free, strict_1200=reordered)


def triangle():
    """A fixed word need not guarantee admission under hostile fork choices."""
    cap, demand = (2, 2, 2, 1, 1, 1), (3, 3, 3)
    incident = ((3, 5), (3, 4), (4, 5))  # receivers AB, BC, CA
    start = (0,) * 6

    @lru_cache(None)
    def relax(q):
        ends = set()
        for i in range(3):
            for j in incident[i]:
                if q[i] > q[j] + 1 and q[j] < cap[j]:
                    r = list(q)
                    r[i] -= 1
                    r[j] += 1
                    ends.update(relax(tuple(r)))
        return frozenset(ends or {q})

    @lru_cache(None)
    def offer(q, i):
        if q[i] == cap[i]:
            return frozenset()
        r = list(q)
        r[i] += 1
        return relax(tuple(r))

    @lru_cache(None)
    def win(q, d):
        if not any(d):
            return q == cap
        for i in range(3):
            children = offer(q, i)
            if d[i] and children:
                tail = tuple(a - (i == j) for j, a in enumerate(d))
                if all(win(r, tail) for r in children):
                    return True
        return False

    possible = guaranteed = words = 0
    for word in product(range(3), repeat=sum(demand)):
        if any(word.count(i) != demand[i] for i in range(3)):
            continue
        words += 1
        states, safe = {start}, True
        for i in word:
            moves = [offer(q, i) for q in states]
            safe &= all(moves)
            states = set().union(*moves)
        possible += cap in states
        guaranteed += safe
    adaptive = win(start, demand)
    assert adaptive and words == 1680 and possible == 972 and guaranteed == 0
    return dict(cap=cap, incident=incident, source_demand=demand, words=words,
                possible=possible, guaranteed=guaranteed, adaptive=adaptive)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks")
    result = {f"{n}_vertices_capacity_0_to_{c}": exhaustive(n, c)
              for n, c in ((1, 7), (2, 5), (3, 3))}
    result["4_vertices_capacity_0_to_2_up_to_renaming"] = exhaustive(4, 2, True)
    result["four_selected_4_vertex_graphs"] = examples()
    totals = {k: sum(row[k] for row in result.values())
              for k in ("graphs", "stable_starts", "occupancies", "priority_orders", "integer_vectors")}
    print(json.dumps(dict(graphs=result, totals=totals, fork=fork(), triangle=triangle(),
                          rank_equals_support=["unrestricted", "mandatory_relaxation",
                                               "adaptive_order_adversarial_hops"]),
                     sort_keys=True))

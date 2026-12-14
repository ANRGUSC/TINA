#!/usr/bin/env python3
"""Maximum warm burst and adaptive source choice via grouped integral flow."""
import json
import random
import sys
from collections import deque

if __package__:
    from . import plan as reference
else:
    import plan as reference

require = reference.require
USAGE = ("python3 flowplan.py [--reverse | --allocate-only] [FILE.json | -]"
         " or python3 flowplan.py --self-check")


def validate(spec):
    """Use the same data model as plan.py without its enumeration limit."""
    fields = {"capacities", "demand", "edges", "exits"}
    if type(spec) is not dict or set(spec) != fields:
        raise ValueError("Expected capacities, demand, edges and exits")
    if any(type(spec[name]) is not list for name in fields):
        raise ValueError("Every field must be a JSON array")
    n = len(spec["capacities"])
    if not n or len(spec["demand"]) != n:
        raise ValueError("Capacities and demand must have the same nonzero length")
    for name in ("capacities", "demand"):
        if any(type(v) is not int or v < 0 for v in spec[name]):
            raise ValueError(f"{name} must contain nonnegative integers")
    for name, size, minimum in (("edges", 3, 1), ("exits", 2, 0)):
        for j, row in enumerate(spec[name]):
            if (type(row) is not list or len(row) != size
                    or any(type(v) is not int for v in row)):
                raise ValueError(f"{name}[{j}] must be an array of {size} integers")
            if any(not 0 <= v < n for v in row[:-1]) or row[-1] < minimum:
                raise ValueError(f"{name}[{j}] has an invalid vertex or penalty")


def _bits(mask):
    """Iterate nonempty mask positions, without iterating over subsets."""
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def _slots(q, profiles):
    """Group empty cells by the sources that can cover them, across all queues."""
    groups = {}
    for v, floor in enumerate(q):
        ends = {}
        mask = 0
        for j, profile in enumerate(profiles):
            top = profile[v]
            if top > floor:
                ends[top] = ends.get(top, 0) | (1 << j)
                mask |= 1 << j
        for top in sorted(ends):
            groups[mask] = groups.get(mask, 0) + top - floor
            mask ^= ends[top]
            floor = top
    return groups


class _Flow:
    """Integral Dinic flow with iterative path search and paired residual edges."""

    def __init__(self, size):
        self.adj = [[] for _ in range(size)]
        self.to, self.rem = [], []

    def edge(self, u, v, capacity):
        arc = len(self.to)
        self.to.extend((v, u))
        self.rem.extend((capacity, 0))
        self.adj[u].append(arc)
        self.adj[v].append(arc ^ 1)
        return arc

    def solve(self, root, sink):
        adj, to, rem = self.adj, self.to, self.rem
        total = 0
        while True:
            level = [-1] * len(adj)
            level[root] = 0
            queue = deque([root])
            while queue:
                u = queue.popleft()
                for arc in adj[u]:
                    v = to[arc]
                    if rem[arc] and level[v] == -1:
                        level[v] = level[u] + 1
                        queue.append(v)
            if level[sink] == -1:
                return total, level  # reachable side of a minimum cut

            cursor = [0] * len(adj)
            path, u = [], root
            while True:
                if u == sink:
                    amount = min(rem[arc] for arc in path)
                    total += amount
                    for arc in path:
                        rem[arc] -= amount
                        rem[arc ^ 1] += amount
                    path.clear()
                    u = root
                    continue
                while cursor[u] < len(adj[u]):
                    arc = adj[u][cursor[u]]
                    if rem[arc] and level[to[arc]] == level[u] + 1:
                        path.append(arc)
                        u = to[arc]
                        break
                    cursor[u] += 1
                else:
                    if u == root:
                        break
                    level[u] = -1  # no more paths through this vertex this phase
                    u = to[path.pop() ^ 1]
                    cursor[u] += 1

    def safe(self, root, sink, active):
        """Find a terminal source component, ignoring all arcs through root."""
        if not active:
            return None
        seen = bytearray(len(self.adj))
        seen[root] = 1

        def mark_predecessors(start):
            seen[start] = 1
            stack = [start]
            while stack:
                u = stack.pop()
                for arc in self.adj[u]:
                    v = self.to[arc]
                    if not seen[v] and self.rem[arc ^ 1]:
                        seen[v] = 1
                        stack.append(v)

        # Mark every source able to reach a group with spare capacity.
        mark_predecessors(sink)
        choice = active[0]
        for j in reversed(active):
            if not seen[j]:
                choice = j
                mark_predecessors(j)
        # Every source reachable from the last new root can reach it back.
        return choice


def _solve(groups, demand):
    """Demand positions are compact source indices, independent of vertex IDs."""
    m = len(demand)
    total = sum(demand)
    root = m + len(groups)
    sink = root + 1
    net = _Flow(sink + 1)
    supply = [net.edge(root, j, d) for j, d in enumerate(demand)]
    bridges = 0
    for group, (mask, count) in enumerate(groups.items(), m):
        net.edge(group, sink, count)
        for j in _bits(mask):
            net.edge(j, group, total + 1)
            bridges += 1
    value, level = net.solve(root, sink)
    selected = [net.rem[arc ^ 1] for arc in supply]
    require(sum(selected) == value, "Flow conservation failed")
    witness = sum(1 << j for j in range(m) if level[j] >= 0)
    deficit = sum(demand[j] for j in _bits(witness)) - sum(
        count for mask, count in groups.items() if mask & witness)
    require(deficit == total - value, "Cut and maximum flow disagree")
    active = [j for j, count in enumerate(selected) if count]
    return selected, witness, net.safe(root, sink, active), bridges


class Policy:
    """Call next_source(), then observe(q) after the mandatory closed relaxation."""

    def __init__(self, spec):
        validate(spec)
        self.cap = spec["capacities"].copy()
        self.demand = spec["demand"].copy()
        self.edges = [tuple(row) for row in spec["edges"]]
        self.exits = [tuple(row) for row in spec["exits"]]
        self.initial = reference.base_profile(self.cap, self.edges, self.exits)
        self.sources = [i for i, d in enumerate(self.demand) if d]
        self._profiles = [reference.cone(self.cap, self.edges, i) for i in self.sources]
        self._groups = _slots(self.initial, self._profiles)
        asked = [self.demand[i] for i in self.sources]
        keep, cut, self._choice, bridges = _solve(self._groups, asked)
        self._left = keep
        self._q = self.initial.copy()
        self.selected = [0] * len(self.cap)
        for i, count in zip(self.sources, keep):
            self.selected[i] = count
        subset = [self.sources[j] for j in _bits(cut)]
        singleton = [0] * len(self.sources)
        for mask, size in self._groups.items():
            for j in _bits(mask):
                singleton[j] += size
        loss = sum(asked) - sum(keep)
        self.bounds = dict(
            active_sources=self.sources.copy(), active_rank=sum(self._groups.values()),
            singleton_ranks=singleton, minimum_loss=loss, maximum_deliveries=sum(keep),
            witness=dict(sources=subset, demand=sum(self.demand[i] for i in subset),
                         rank=sum(n for mask, n in self._groups.items() if cut & mask),
                         deficit=loss),
            slot_groups=len(self._groups), bridges=bridges)

    def next_source(self):
        """The next safe vertex, or None once all selected offers have been made."""
        return None if self._choice is None else self.sources[self._choice]

    def observe(self, after):
        """Consume one observation of a closed stable state after the chosen offer."""
        j = self._choice
        if j is None:
            raise ValueError("Batch already complete")
        if (len(after) != len(self.cap)
                or any(type(n) is not int or not 0 <= n <= c for n, c in zip(after, self.cap))):
            raise ValueError("Invalid observed occupancy")
        if any(after[v] < self.cap[v] and after[u] > after[v] + h
               for u, v, h in self.edges):
            raise ValueError("Relaxation has not finished")
        changed = [v for v, (a, b) in enumerate(zip(self._q, after)) if a != b]
        if len(changed) != 1 or after[changed[0]] != self._q[changed[0]] + 1:
            raise ValueError("Expected exactly one new occupied cell")
        v = changed[0]
        mask = sum(1 << k for k, profile in enumerate(self._profiles) if profile[v] >= after[v])
        if not mask & (1 << j) or not self._groups.get(mask):
            raise ValueError("Observed cell outside the chosen source's remaining profile")

        self._groups[mask] -= 1
        if not self._groups[mask]:
            del self._groups[mask]
        self._left[j] -= 1
        self._q = list(after)
        if any(self._left):
            keep, _, self._choice, _ = _solve(self._groups, self._left)
            require(keep == self._left, "The remaining batch became infeasible")
        else:
            self._choice = None


def allocate(spec):
    """Select a maximum batch and certify its size without replaying any packets."""
    p = Policy(spec)
    return dict(initial=p.initial, demand=p.demand, selected=p.selected, bounds=p.bounds)


def plan(spec, reverse=False):
    """Replay an adaptive maximum batch, all refusals, and full warm recovery."""
    p = Policy(spec)
    live = p.edges + [(i, None, h) for i, h in p.exits]
    closed = p.edges
    if reverse:
        closed, live = closed[::-1], live[::-1]
    q = p.initial.copy()
    require(reference.settle(q, p.cap, live) == (0, 0), "Initial state is not live-stable")
    accepted, order, hops = [0] * len(q), [], 0
    while (i := p.next_source()) is not None:
        require(reference.offer(q, p.cap, i), "Chosen source has no space")
        hops += reference.settle(q, p.cap, closed)[0]
        p.observe(q)
        accepted[i] += 1
        if len(order) < reference.ORDER_LIMIT:
            order.append(i)
    require(accepted == p.selected, "Selected batch was not realized")
    rejected = [d - a for d, a in zip(p.demand, accepted)]
    for i, count in enumerate(rejected):
        if count:
            require(not reference.offer(q, p.cap, i), "An extra offer could be admitted")
    filled = q.copy()
    recovery, delivered = reference.settle(q, p.cap, live)
    require(q == p.initial and delivered == sum(accepted), "Warm recovery failed")
    require(sum(rejected) == p.bounds["minimum_loss"], "Refusals and certified loss differ")
    return dict(initial=p.initial, filled=filled, final=q, demand=p.demand,
                accepted=accepted, rejected=rejected, delivered=delivered,
                loss=sum(rejected), admission_order=order,
                order_omitted=delivered - len(order), bounds=p.bounds,
                transfer_order="reverse" if reverse else "listed",
                movements=dict(fill_internal=hops, recovery_internal=recovery, exits=delivered,
                               failed_transmissions=0, total=hops + recovery + delivered))


def large_example():
    """A 50-source bottleneck hidden by the total available room."""
    return dict(capacities=[2] * 50 + [1] * 50, demand=[3] * 25 + [1] * 25 + [0] * 50,
                edges=[[i, j, 1] for i in range(50) for j in range(50, 75 if i < 25 else 100)],
                exits=[[j, 0] for j in range(50, 100)])


def _small_check(spec, rng):
    """Subset enumeration occurs only in this test oracle."""
    for reverse in (False, True):
        expected = reference.plan(spec, reverse)
        actual = plan(spec, reverse)
        for key in ("initial", "final", "delivered", "loss"):
            require(actual[key] == expected[key], f"Subset replay differs on {key}")
        for key in ("active_sources", "active_rank", "singleton_ranks", "minimum_loss",
                    "maximum_deliveries"):
            require(actual["bounds"][key] == expected["bounds"][key], f"Bound differs on {key}")

    # Check the cut directly from queue heights, without using grouped slots.
    p = Policy(spec)
    witness = p.bounds["witness"]
    cover = p.initial.copy()
    for i in witness["sources"]:
        cover = list(map(max, cover, reference.cone(p.cap, p.edges, i)))
    rank = sum(cover) - sum(p.initial)
    require(witness["rank"] == rank and witness["demand"] - rank == expected["loss"],
            "Independent cut check failed")

    # In a third run, vary the move order after each offer. Inspect every tight
    # subset at every decision to test the residual choice independently.
    q = p.initial.copy()
    decisions = 0
    while (i := p.next_source()) is not None:
        demand = [0] * len(q)
        for s, count in zip(p.sources, p._left):
            demand[s] = count
        selected, slack, _ = reference.allocate(q, p._profiles, p.sources, demand)
        require(selected == demand, "Subset oracle reports an infeasible remainder")
        require(p._groups == _slots(q, p._profiles), "Residual groups disagree with heights")
        chosen = 1 << p.sources.index(i)
        overlap = 0
        for mask in p._groups:
            if mask & chosen:
                overlap |= mask
        require(all(a or mask & chosen or not mask & overlap for mask, a in enumerate(slack)),
                "Chosen source intersects a tight group excluding it")
        require(reference.offer(q, p.cap, i), "No room during shuffled replay")
        edges = p.edges.copy()
        rng.shuffle(edges)
        reference.settle(q, p.cap, edges)
        p.observe(q)
        decisions += 1
    live = p.edges + [(i, None, h) for i, h in p.exits]
    rng.shuffle(live)
    _, sent = reference.settle(q, p.cap, live)
    require(q == p.initial and sent == decisions == expected["delivered"],
            "Shuffled recovery failed")
    return decisions


def self_check():
    seed = 1729
    rng = random.Random(seed)
    cases = [entry["input"] for entry in reference.demos(False).values()]
    cases += [dict(capacities=[0], demand=[0], edges=[], exits=[]),
              dict(capacities=[2, 1], demand=[8, 3], edges=[[0, 1, 1]], exits=[])]
    for _ in range(200):
        n = rng.randint(1, 8)
        cases.append(dict(capacities=[rng.randrange(7) for _ in range(n)],
                          demand=[rng.randrange(7) for _ in range(n)],
                          edges=[[i, j, rng.randint(1, 3)] for i in range(n)
                                 for j in range(n) if rng.randrange(4) == 0],
                          exits=[[i, rng.randrange(3)] for i in range(n) if rng.randrange(2)]))
    decisions = sum(_small_check(spec, rng) for spec in cases)
    large = large_example()
    for reverse in (False, True):
        result = plan(large, reverse)
        bound = result["bounds"]
        require((bound["active_rank"], result["delivered"], result["loss"]) == (100, 75, 25),
                "Incorrect throughput on 50 sources")
        require(bound["witness"] == dict(sources=list(range(25)), demand=75, rank=50,
                                         deficit=25), "Unexpected 50-source cut")
    huge = allocate(dict(capacities=[10**18], demand=[10**18 + 3], edges=[], exits=[[0, 0]]))
    require(huge["selected"] == [10**18] and huge["bounds"]["slot_groups"] == 1,
            "High-capacity grouping failed")
    return dict(seed=seed, small_graphs=len(cases), subset_replays=2 * len(cases),
                shuffled_decisions_checked=decisions, high_capacity=huge["selected"][0],
                large=dict(sources=50, rank=bound["active_rank"], delivered=result["delivered"],
                           loss=result["loss"], slot_groups=bound["slot_groups"],
                           bridges=bound["bridges"], orders_checked=2))


def main(args):
    if args in (["-h"], ["--help"]):
        return dict(usage=USAGE, default="50-source example", order_limit=reference.ORDER_LIMIT)
    if args == ["--self-check"]:
        return self_check()
    reverse, batch = "--reverse" in args, "--allocate-only" in args
    paths = [arg for arg in args if arg not in ("--reverse", "--allocate-only")]
    if (len(paths) > 1 or (paths and paths[0] != "-" and paths[0].startswith("-"))
            or len(args) != len(paths) + reverse + batch or (reverse and batch)):
        raise ValueError(USAGE)
    if not paths:
        spec = large_example()
    elif paths[0] == "-":
        spec = json.load(sys.stdin)
    else:
        with open(paths[0], encoding="utf-8") as stream:
            spec = json.load(stream)
    return allocate(spec) if batch else plan(spec, reverse)


if __name__ == "__main__":
    try:
        print(json.dumps(main(sys.argv[1:]), sort_keys=True))
    except (ValueError, OSError, RecursionError) as exc:
        print(json.dumps({"error": str(exc)}))
        sys.exit(2)
    except RuntimeError as exc:
        print(json.dumps({"error": str(exc)}))
        sys.exit(1)

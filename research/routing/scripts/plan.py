#!/usr/bin/env python3
"""Exact small-source admission planner and serial pressure replay. JSON in/out."""
import json
import sys

MAX_ACTIVE = 12
ORDER_LIMIT = 256
USAGE = "python3 plan.py [--reverse] [FILE.json | -]"


def validate(spec):
    fields = {"capacities", "edges", "exits", "demand"}
    if type(spec) is not dict or set(spec) != fields:
        raise ValueError("Expected an object with capacities, edges, exits and demand")
    if any(type(spec[name]) is not list for name in fields):
        raise ValueError("Each field must be a JSON array")
    n = len(spec["capacities"])
    if not n or len(spec["demand"]) != n:
        raise ValueError("Capacities and demand must have the same nonzero length")
    for name in ("capacities", "demand"):
        if any(type(a) is not int or a < 0 for a in spec[name]):
            raise ValueError(f"{name} must contain nonnegative integers")
    if sum(d > 0 for d in spec["demand"]) > MAX_ACTIVE:
        raise ValueError(f"At most {MAX_ACTIVE} vertices may have positive demand")
    for name, size, minimum in (("edges", 3, 1), ("exits", 2, 0)):
        for j, row in enumerate(spec[name]):
            if (type(row) is not list or len(row) != size
                    or any(type(a) is not int for a in row)):
                raise ValueError(f"{name}[{j}] must be an array of {size} integers")
            if any(not 0 <= v < n for v in row[:-1]):
                raise ValueError(f"{name}[{j}] vertex outside 0..{n-1}")
            if row[-1] < minimum:
                raise ValueError(f"{name}[{j}] penalty must be at least {minimum}")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def base_profile(cap, edges, exits):
    b = cap.copy()
    for v, h in exits:
        b[v] = min(b[v], h)
    while True:
        old = b.copy()
        for u, v, h in edges:
            if b[v] < cap[v]:  # a full receiver imposes no upstream bound
                b[u] = min(b[u], b[v] + h)
        if old == b:
            return b


def cone(cap, edges, source):
    e = [0] * len(cap)
    e[source] = cap[source]
    while True:
        old = e.copy()
        for u, v, h in edges:
            e[v] = max(e[v], min(cap[v], e[u] - h))
        if old == e:
            return e


def allocate(b, profiles, sources, demand):
    """Compute every rank, a maximum deficit, and a maximum feasible subvector."""
    size = 1 << len(sources)
    masks = range(1, size)
    last = [(s & -s).bit_length() - 1 for s in range(size)]
    prev = [s & (s-1) for s in range(size)]
    rank, height, asked = ([0] * size for _ in range(3))
    for v, floor in enumerate(b):
        for s in masks:
            height[s] = max(height[prev[s]], profiles[last[s]][v] - floor)
            rank[s] += height[s]
    for s in masks:
        asked[s] = asked[prev[s]] + demand[sources[last[s]]]
    witness = max(range(size), key=lambda s: asked[s] - rank[s])
    loss = asked[witness] - rank[witness]  # includes the empty subset

    # Add as much of each demand as the tightest relevant bound permits.
    slack, keep = rank.copy(), [0] * len(demand)
    for j, i in enumerate(sources):
        containing = [s for s in masks if s & (1 << j)]
        keep[i] = min(demand[i], min(slack[s] for s in containing))
        for s in containing:
            slack[s] -= keep[i]
    require(sum(demand) - sum(keep) == loss, "Deficit and greedy optimum disagree")
    bounds = dict(active_sources=sources, active_rank=rank[-1],
                  singleton_ranks=[rank[1 << j] for j in range(len(sources))],
                  minimum_loss=loss, maximum_deliveries=sum(demand)-loss,
                  witness=dict(sources=[i for j, i in enumerate(sources) if witness & (1 << j)],
                               demand=asked[witness], rank=rank[witness], deficit=loss))
    return keep, slack, bounds


def settle(q, cap, events):
    """Take the first eligible event and rescan after every single move."""
    hops = exits = 0
    while True:
        for u, v, h in events:
            if v is None:
                if q[u] <= h:
                    continue
                q[u] -= 1
                exits += 1
            elif q[v] < cap[v] and q[u] > q[v] + h:
                q[u] -= 1
                q[v] += 1
                hops += 1
            else:
                continue
            break
        else:
            return hops, exits


def offer(q, cap, source):
    if q[source] == cap[source]:
        return False
    q[source] += 1
    return True


def plan(spec, reverse=False):
    validate(spec)
    cap, demand = spec["capacities"], spec["demand"]
    edges, exits = spec["edges"], spec["exits"]
    b = base_profile(cap, edges, exits)
    sources = [i for i, count in enumerate(demand) if count]
    profiles = [cone(cap, edges, i) for i in sources]
    left, slack, bounds = allocate(b, profiles, sources, demand)
    live = edges + [[u, None, h] for u, h in exits]
    if reverse:
        edges, live = edges[::-1], live[::-1]
    q, order = b.copy(), []
    require(settle(q, cap, live) == (0, 0), "Initial state is not live-stable")
    accepted, rejected = [0] * len(cap), [0] * len(cap)
    pending = sum(1 << j for j, i in enumerate(sources) if left[i])
    fill_moves = 0
    while pending:
        # First positive-demand tight mask is inclusion-minimal.
        group = next((s for s, a in enumerate(slack) if not a and s & pending), pending)
        bit = (group & pending) & -(group & pending)
        i = sources[bit.bit_length() - 1]
        before = q.copy()
        require(offer(q, cap, i), "Selected source is already full")
        accepted[i] += 1
        left[i] -= 1
        if not left[i]:
            pending ^= bit
        if len(order) < ORDER_LIMIT:
            order.append(i)
        fill_moves += settle(q, cap, edges)[0]

        # One relaxed offer occupies one new cell. Recompute residual slack
        # by subtracting one from precisely the subsets covering that cell.
        changed = [v for v, count in enumerate(before) if count != q[v]]
        require(len(changed) == 1, "A relaxed admission changed multiple vertices")
        v = changed[0]
        cover = sum(1 << j for j, e in enumerate(profiles) if e[v] >= q[v])
        require(q[v] == before[v]+1 and cover & bit, "Cell outside its source profile")
        for s in range(1, len(slack)):
            slack[s] += bool(s & bit) - bool(s & cover)
        require(min(slack) >= 0, "Residual demand is infeasible")

    for i in sources:
        remaining = demand[i] - accepted[i]
        if remaining:
            require(not offer(q, cap, i), "A planned refusal could be admitted")
            # A refusal leaves the state unchanged. Subsequent copies are identical.
            rejected[i] = remaining
    filled = q.copy()
    recovery_moves, delivered = settle(q, cap, live)
    require(q == b and delivered == sum(accepted), "Recovery conservation failed")
    require(sum(rejected) == bounds["minimum_loss"], "Refusals differ from minimum loss")
    return dict(initial=b, filled=filled, final=q, demand=demand, accepted=accepted,
                rejected=rejected, delivered=delivered, loss=sum(rejected),
                admission_order=order, order_omitted=sum(accepted)-len(order),
                transfer_order="reverse" if reverse else "listed", bounds=bounds,
                movements=dict(fill_internal=fill_moves, recovery_internal=recovery_moves,
                               exits=delivered, failed_transmissions=0,
                               total=fill_moves+recovery_moves+delivered))


def demos(reverse):
    triangle = dict(capacities=[2, 2, 2, 1, 1, 1],
                    edges=[[0,3,1], [0,5,1], [1,3,1], [1,4,1], [2,4,1], [2,5,1]],
                    exits=[[3,0], [4,0], [5,0]], demand=[2,2,2,0,0,0])
    cases = dict(triangle=triangle, overload=dict(triangle, demand=[4,1,1,0,0,0]))
    for k in (1, 2):
        cases[f"avalanche_{k}"] = dict(capacities=[10,k], edges=[[0,1,1]],
                                       exits=[[1,1]], demand=[9,0])
    results = {}
    for name, spec in cases.items():
        results[name] = dict(input=spec, result=plan(spec, reverse))
    require([item["result"]["delivered"] for item in results.values()] == [6, 5, 0, 9],
            "Unexpected demo throughput")
    return results


def main(args):
    if args in (["-h"], ["--help"]):
        return dict(usage=USAGE, fields=["capacities", "edges", "exits", "demand"],
                    active_source_limit=MAX_ACTIVE, admission_order_limit=ORDER_LIMIT)
    reverse = "--reverse" in args
    if reverse:
        args.remove("--reverse")
    if len(args) > 1 or (args and args[0].startswith("-") and args[0] != "-"):
        raise ValueError(USAGE)
    if not args:
        return demos(reverse)
    if args[0] == "-":
        return plan(json.load(sys.stdin), reverse)
    with open(args[0], encoding="utf-8") as stream:
        return plan(json.load(stream), reverse)


if __name__ == "__main__":
    try:
        print(json.dumps(main(sys.argv[1:]), sort_keys=True))
    except (ValueError, OSError, RecursionError) as exc:
        print(json.dumps({"error": str(exc)}))
        sys.exit(2)
    except RuntimeError as exc:
        print(json.dumps({"error": str(exc)}))
        sys.exit(1)

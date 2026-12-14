"""Two held-route epochs on a three-relay graph, exact and deterministic.

A mask bit equal to 1 means that exit works. Integer masses clear all
denominators. A policy can condition on old reports and its own actions.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import permutations, product
import json

LANES = range(3)
MASKS = range(8)
DELAY = (1, 2, 3)
# Changes, source setup losses, relay rejections, failed exit attempts,
# residents delivered by recovery, total unique deliveries, data attempts.
CH, S, R, F, Q, Y, T = range(7)
BASE = 32
NAMES = ("changes", "setup", "rejected", "failed", "recovery", "delivered", "attempts")


def live(mask, lane):
    return (mask >> lane) & 1


def redraw(mask):
    # 1/4 uniform over all masks, 3/4 uniform over nonempty proper masks.
    return 1 if mask in (0, 7) else 5


def sum_rows(rows):
    return tuple(map(sum, zip(*rows)))


def weighted(dist, values):
    return tuple(sum(w * x for w, x in zip(dist.values(), column))
                 for column in zip(*(values[k] for k in dist)))


def replay(pair, length, toll, action):
    """Slot-level packet replay. A callable rule can see current queues."""
    queue = [None] * 3
    departed, lost = set(), set()
    installed = changes = setup = rejected = failures = attempts = 0
    for t in range(2 * length):
        packet = t
        epoch, within = divmod(t, length)
        mask = pair[epoch]
        if callable(action):
            lane = action(tuple(int(x is not None) for x in queue), installed, within)
        else:
            lane = action[epoch]
        change = lane != installed
        changes += change
        installed = lane
        if change and toll:
            setup += 1
            lost.add(packet)
        else:
            attempts += 1
            if queue[lane] is not None:
                rejected += 1
                lost.add(packet)
            else:
                queue[lane] = packet
        # Old residents get exit opportunities even during reconfiguration.
        for i, head in enumerate(queue):
            if head is None:
                continue
            attempts += 1
            if live(mask, i):
                departed.add(head)
                queue[i] = None
            else:
                failures += 1
    recovery = 0
    for head in queue:
        if head is not None:
            recovery += 1
            attempts += 1
            departed.add(head)
    assert not departed & lost and departed | lost == set(range(2 * length))
    assert len(departed) + setup + rejected == 2 * length
    assert attempts == 2 * len(departed) + rejected + failures
    return changes, setup, rejected, failures, recovery, len(departed), attempts


def counts(pair, length, toll, action):
    """Independent epoch-level accounting, checked against packet IDs."""
    installed = changes = setup = rejected = failures = 0
    queue = [0] * 3
    for mask, lane in zip(pair, action):
        change = lane != installed
        changes += change
        paid = toll * change
        setup += paid
        installed = lane
        for i, q in enumerate(queue):
            sent = (length - paid) if lane == i else 0
            if live(mask, i):
                # A full live relay can reject its first packet before service.
                rejected += int(q and sent and not paid)
                queue[i] = 0
            else:
                rejected += max(0, q + sent - 1)
                failures += length if q else sent
                queue[i] = min(1, q + sent)
    delivered = 2 * length - setup - rejected
    attempts = 2 * length - setup + delivered + failures
    return changes, setup, rejected, failures, sum(queue), delivered, attempts


def local(held, order=LANES):
    def choose(queue, installed, within):
        if held and within:
            return installed
        # Maximize (1 - q_i)/ETX_i, ETX_i=1. Stay on a tie, then A, B, C.
        return min(order, key=lambda i: (queue[i], i != installed))
    return choose


def channel(p):
    """Aggregate all histories. Inputs sampled at boundaries -3,-2,-1,0,1."""
    a, d = p.numerator, p.denominator
    transition = [[BASE * a * int(x == y) + (d - a) * redraw(y)
                   for y in MASKS] for x in MASKS]
    assert sum(map(redraw, MASKS)) == BASE
    assert all(sum(row) == BASE * d and min(row) > 0 for row in transition)
    # An epoch-s sample reaches its controller at s + DELAY[i].
    initial = [(s + 3, i) for s in range(-3, 1) for i in LANES
               if s + DELAY[i] <= 0]
    updates = [(s + 3, i) for s in range(-3, 1) for i in LANES
               if s + DELAY[i] == 1]
    assert len(initial) == 6 and len(updates) == 3
    cells = defaultdict(lambda: defaultdict(lambda: defaultdict(int)))
    pairs = defaultdict(int)
    for history in product(MASKS, repeat=5):
        z, u, v, x, y = history
        w = (redraw(z) * transition[z][u] * transition[u][v]
             * transition[v][x] * transition[x][y])
        h = tuple(live(history[s], i) for s, i in initial)
        new = tuple(live(history[s], i) for s, i in updates)
        cells[h][new][x, y] += w
        pairs[x, y] += w
    mass = BASE * (BASE * d) ** 4
    assert sum(pairs.values()) == mass
    assert len(cells) == 64 and all(len(row) == 8 for row in cells.values())
    # The epoch-zero marginal is stationary and each root has its full past.
    assert all(w * BASE * (BASE * d) == mass * redraw(x) * transition[x][y]
               for (x, y), w in pairs.items())
    return mass, pairs, cells


def compile_tree(cells, table):
    """Each root has three branches. Each branch has three final actions
    per report cell. Entries are unnormalized world-weighted count vectors."""
    def branch(children, i):
        return [tuple(weighted(dist, table[i, j]) for j in LANES)
                for dist in children.values()]

    return [tuple(branch(children, i) for i in LANES)
            for children in cells.values()]


def causal_trees(pairs, delayed, table):
    fresh = defaultdict(dict)
    for (x, y), w in pairs.items():
        fresh[x][y] = {(x, y): w}
    # The controller observing only immediate queues learns the status of
    # the *selected* exit. This partition depends on the first action.
    queue_root = []
    for i in LANES:
        by_bit = defaultdict(dict)
        for (x, y), w in pairs.items():
            by_bit[live(x, i)][x, y] = w
        queue_root.append([tuple(weighted(dist, table[i, j]) for j in LANES)
                           for dist in by_bit.values()])
    return {"mixed": compile_tree(delayed, table),
            "fresh": compile_tree(fresh, table),
            "queue": [tuple(queue_root)]}


def solve(tree, key):
    """Bellman backup over observed histories, with alphabetic final ties."""
    def root_value(root):
        return min((sum_rows(min(options, key=key) for options in branch)
                    for branch in root), key=key)
    return sum_rows(root_value(root) for root in tree)


def solve_slot_queue(pairs, length, toll, key):
    """An unrestricted causal controller with current queues and no telemetry.
    The posterior is the original pair mass restricted to the compatible
    support. Decisions include both the installed path and the current time.
    """
    @cache
    def dp(t, old, q, support):
        mass = sum(pairs[p] for p in support)
        if t == 2 * length:
            n = q.bit_count() * mass
            return (0, 0, 0, 0, n, n, n), None

        def branch(i):
            change = i != old
            setup = toll * change
            rejected = (1 - setup) * live(q, i)
            occupied = q | ((1 - setup) << i)
            groups = defaultdict(list)
            failed = 0
            for pair in support:
                residue = occupied & ~pair[t // length]
                groups[residue].append(pair)
                failed += pairs[pair] * residue.bit_count()
            work = mass * occupied.bit_count()
            now = (mass * change, mass * setup, mass * rejected, failed, 0,
                   work - failed, work + mass * (1 - setup))
            child = {r: dp(t + 1, i, r, tuple(group)) for r, group in groups.items()}
            return (sum_rows([now] + [v for v, _ in child.values()]),
                    (i, {r: node for r, (_, node) in child.items()}))

        return min(map(branch, LANES), key=lambda item: key(item[0]))

    value, root = dp(0, 0, 0, tuple(pairs))
    dp.cache_clear()

    # Re-run the selected tree against independent packet-ID dynamics.
    def audit(pair):
        node = None

        def choose(q, old, within):
            nonlocal node
            bits = sum(status << i for i, status in enumerate(q))
            node = root if node is None else node[1][bits]
            return node[0]

        return replay(pair, length, toll, choose)
    assert value == weighted(pairs, {p: audit(p) for p in pairs})
    return value


def pooled(row):
    assert row[Y] > 0
    return Fraction(row[T], row[Y])


def optimize(minimize):
    """Exact minimum drops, and separately minimum ratio of pooled counts."""
    by_loss = minimize(lambda r: (-r[Y], r[T]))
    candidate = pooled(by_loss)
    steps = []
    while True:
        n, d = candidate.numerator, candidate.denominator
        by_ratio = minimize(lambda r: (d * r[T] - n * r[Y], -r[Y]))
        residual = d * by_ratio[T] - n * by_ratio[Y]
        steps.append((str(candidate), residual))
        if residual == 0:
            break
        assert residual < 0
        candidate = pooled(by_ratio)
    assert by_loss[Y] >= by_ratio[Y] > 0
    assert by_ratio[T] * by_loss[Y] <= by_loss[T] * by_ratio[Y]
    return by_loss, by_ratio, steps


def evaluate(length, toll, channel_data):
    assert length >= 2 and toll in (0, 1)
    mass, pairs, cells = channel_data
    table = {(i, j): {pair: counts(pair, length, toll, (i, j))
                      for pair in pairs} for i in LANES for j in LANES}
    for actions, values in table.items():
        for pair, row in values.items():
            assert row == replay(pair, length, toll, actions)
    results, certificates = {}, {}
    for name, tree in causal_trees(pairs, cells, table).items():
        loss, ratio, steps = optimize(lambda key: solve(tree, key))
        results[name + "_loss"] = loss
        results[name + "_ratio"] = ratio
        certificates[name] = steps
    loss, ratio, steps = optimize(lambda key: solve_slot_queue(pairs, length, toll, key))
    results["slot_queue_loss"] = loss
    results["slot_queue_ratio"] = ratio
    certificates["slot_queue"] = steps
    for name, held, price in (("local_hold", True, toll),
                              ("local_slot", False, toll),
                              ("local_free", False, 0)):
        results[name] = weighted(pairs, {pair: replay(pair, length, price, local(held))
                                          for pair in pairs})
    for row in results.values():
        assert row[Y] + row[S] + row[R] == 2 * length * mass
        assert row[T] == 2 * row[Y] + row[R] + row[F]
    # Independently enumerate all 27 deterministic observed-queue policies
    # with a held route. The case split uses only the chosen first lane.
    alternatives = []
    for i, if_full, if_empty in product(LANES, repeat=3):
        values = {(x, y): table[i, if_empty if live(x, i) else if_full][x, y]
                  for x, y in pairs}
        alternatives.append(weighted(pairs, values))
    assert max(r[Y] for r in alternatives) == results["queue_loss"][Y]
    assert min(map(pooled, alternatives)) == pooled(results["queue_ratio"])

    # Finer information or extra action times must weakly improve either
    # separately optimized criterion under the same physical constraints.
    for richer, coarser in (("fresh", "mixed"), ("fresh", "queue"),
                           ("slot_queue", "queue")):
        assert results[richer + "_loss"][Y] >= results[coarser + "_loss"][Y]
        assert pooled(results[richer + "_ratio"]) <= pooled(results[coarser + "_ratio"])
    for cls, rule in (("slot_queue", "local_slot"), ("queue", "local_hold")):
        assert results[cls + "_loss"][Y] >= results[rule][Y]
        assert pooled(results[cls + "_ratio"]) <= pooled(results[rule])

    # The initially installed A can break symmetry. Check all tie orders.
    ties = []
    for order in permutations(LANES):
        alternative = {pair: replay(pair, length, toll, local(False, order))
                       for pair in pairs}
        ties.append(weighted(pairs, alternative))
    assert ties[0] == results["local_slot"]
    return results, certificates, ties


def summary(row, mass):
    out = {name: str(Fraction(v, mass)) for name, v in zip(NAMES, row)}
    out["drops"] = str(Fraction(row[S] + row[R], mass))
    out["pooled"] = str(Fraction(row[T], row[Y]))
    return out


def case(p, length, toll, data):
    mass = data[0]
    rows, certificates, ties = evaluate(length, toll, data)
    remote = rows["mixed_loss"]
    local_row = rows["local_slot"]
    sampled = (Fraction(0), Fraction(1, 2), Fraction(15, 16), Fraction(31, 32))
    if toll and length == 3 and p in sampled:
        # All comparisons use integer products or exact rationals.
        assert all(row[Y] == local_row[Y] for row in ties)
        assert rows["slot_queue_ratio"][S] == 5 * mass
        assert pooled(rows["slot_queue_ratio"]) == Fraction(5, 2)
        if p == 0:
            assert all(row[Y] > remote[Y] and
                       pooled(row) < pooled(rows["mixed_ratio"]) for row in ties)
            assert local_row[Y] * 16 == 77 * mass
            assert pooled(local_row) == Fraction(887, 308)
            assert remote[Y] * 4 == 15 * mass
            assert pooled(rows["mixed_ratio"]) == Fraction(13, 4)
        elif p == Fraction(31, 32):
            assert remote[Y] > rows["slot_queue_loss"][Y]
            assert pooled(remote) < pooled(rows["slot_queue_ratio"])
            assert rows["slot_queue_loss"][Y] * 1024 == 5393 * mass
            assert 1000 * (6 * mass - remote[Y]) < 682 * mass
            assert pooled(remote) < Fraction(2106, 1000)
            assert rows["local_free"][Y] > remote[Y]
        elif p in (Fraction(1, 2), Fraction(15, 16)):
            assert local_row[Y] > remote[Y] and pooled(remote) < pooled(local_row)
    if not toll and length == 3 and p == Fraction(31, 32):
        assert local_row[Y] > remote[Y] and pooled(remote) < pooled(local_row)
    return {"persist": str(p), "hold": length, "switch_slots": toll,
            "mass": mass, "results": {k: summary(v, mass) for k, v in rows.items()},
            "ratio_tests": certificates,
            "tie_orders": {"count": len(ties),
                           "worst_pooled": str(max(map(pooled, ties))),
                           "worst_drops": str(2 * length -
                                              Fraction(min(v[Y] for v in ties), mass))}}


def main():
    cases = []
    for p in (Fraction(0), Fraction(1, 2), Fraction(15, 16), Fraction(31, 32)):
        data = channel(p)
        cases.append(case(p, 3, 1, data))
        if p in (0, Fraction(31, 32)):
            cases.append(case(p, 3, 0, data))
            for length in (2, 4):
                cases.append(case(p, length, 1, data))
    print(json.dumps({"mask_history_count": 8**5, "report_delays_epochs": DELAY,
                      "first_cells": 64, "second_cells": 512,
                      "replayed_held_traces_per_case": 8**2 * 3**2,
                      "redraw_weights": list(map(redraw, MASKS)), "cases": cases},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

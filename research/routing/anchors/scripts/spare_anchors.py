"""Exact packet replays for anchors/spare.md. No optimization over policies."""

import json
from fractions import Fraction as Q
from itertools import combinations, product
from typing import NamedTuple


COMPLETE = ("ABC", "ABC")
PATH = ("AB", "BC")
SPLIT = ("A", "BC")
EMPTY = frozenset()
ALL = frozenset("ABC")
AB = frozenset("AB")
MASKS = tuple(frozenset(x) for n in range(4) for x in combinations("ABC", n))
STATES = [(q, EMPTY) for q in MASKS if q] + [(EMPTY, p) for p in MASKS if len(p) == 2]


def check(label, got, expected):
    if got != expected:
        raise ValueError(f"{label}: got {got!r}, expected {expected!r}")


def matchings(graph):
    # A dash represents an unused source. Keep one legal assignment per target set.
    return {frozenset((a, b)) - {"-"}: (a, b)
            for a, b in product("-" + graph[0], "-" + graph[1]) if a != b or a == "-"}


class Step(NamedTuple):
    queue: frozenset
    tested: frozenset
    delivered: int
    attempts: int


def slot(actions, queue, live, targets):
    if targets not in actions:
        raise ValueError(f"unmatchable targets {sorted(targets)}")
    sent = [label for label in actions[targets] if label != "-"]
    check("rejections", len(queue.intersection(sent)), 0)
    tested = queue.union(sent)
    return Step(tested - live, tested, len(tested & live), len(sent) + len(tested))


def graph_values(graph):
    actions = matchings(graph)
    # Fixed AB. On a copy only vacant members receive a new packet.
    y = t = 0
    ranks = {}
    for live in MASKS:
        first = slot(actions, EMPTY, live, AB)
        again = slot(actions, first.queue, live, AB - first.queue)
        check("fixed pair", again.queue, first.queue)
        y += again.delivered
        t += again.attempts
        ranks[live] = max(slot(actions, EMPTY, live, d).delivered for d in actions)
    return {"fixed_y": Q(y, 8), "fixed_t": Q(t, 8), "mean_rank": Q(sum(ranks.values()), 8),
            "rank_BC": ranks[frozenset("BC")]}


def epoch(actions, state, live, b, wait):
    queue, pair = state
    y = t = 0
    for j in range(b):
        targets = ALL - queue if queue else pair
        if wait and j == 0 and len(queue) == 1:
            targets = frozenset([min(targets)])
        step = slot(actions, queue, live, targets)
        y += step.delivered
        t += step.attempts
        queue = step.queue
        # The next queue reveals the result only on attempted labels.
        pair = EMPTY if queue else frozenset(sorted(step.tested)[:2])
    return (queue, pair), (Q(y, b), Q(t - 2 * y, b))


def policy(graph, b, wait):
    actions = matchings(graph)
    rows, rewards = {}, {}
    for state in STATES:
        q = len(state[0])
        counts = [0] * 4
        for live in MASKS:
            after, _ = epoch(actions, state, live, b, wait)
            k = len(after[0])
            counts[k] += 1
            same, reward = epoch(actions, after, live, b, wait)
            check("copy state", same, after)
            check(f"copy reward at {k}", reward, rewards.setdefault(k, reward))
        row = tuple(Q(n, 8) for n in counts)
        check(f"row at {q}", row, rows.setdefault(q, row))
        expected = (2, 2, 3, 1) if q == 0 or (wait and q == 1) else (1, 3, 3, 1)
        check(f"fresh counts at {q}", tuple(counts), expected)

    # Solve for mass w on starting states that test only two labels.
    group = 2 if wait else 1
    a, c = sum(rows[0][:group]), sum(rows[3][:group])
    w = c / (1 - a + c)
    pi = tuple(w * x + (1 - w) * z for x, z in zip(rows[0], rows[3]))

    def mean(values):
        return sum(p * values[q] for q, p in enumerate(pi))

    matrix = [rows[q] for q in range(4)]
    check("stationarity", tuple(mean(col) for col in zip(*matrix)), pi)
    y, f = (mean([rewards[q][i] for q in range(4)]) for i in range(2))
    return {"rows": matrix, "pi": pi, "y": y, "f": f}


def boundary(graph, b, fixed):
    full, wait = (policy(graph, b, flag) for flag in (False, True))
    check("full search", (full["y"], full["f"]), (Q(11, 8), Q(83, 56)))
    check("waiting", (wait["y"], wait["f"]), (Q(11, 8) - Q(5, 16 * b), Q(23, 16)))
    y0 = fixed["fixed_y"]
    f0 = fixed["fixed_t"] - 2 * y0

    def chord(end, y):
        return f0 + (end["f"] - f0) * (y - y0) / (end["y"] - y0)

    gap = chord(full, wait["y"]) - wait["f"]
    check("saving", gap, {8: Q(-5, 896), 9: 0, 10: Q(1, 224)}[b])
    floor = Q(5, 4)
    full_cost, wait_cost = (2 + chord(end, floor) / floor for end in (full, wait))
    check("full chord at floor", full_cost, Q(107, 35))
    if b == 10:
        check("waiting chord at floor", wait_cost, Q(168, 55))
        check("floor saving", full_cost - wait_cost, Q(1, 385))
    summary = {"full": full, "wait_pi": wait["pi"], "wait_rows": wait["rows"],
               "wait_f": wait["f"], "full_floor_cost": full_cost}
    return summary, {"wait_y": wait["y"], "saving": gap, "wait_floor_cost": wait_cost}


def forgotten_pair(graph):
    actions = matchings(graph)
    live = frozenset("AC")
    first = slot(actions, frozenset("C"), live, frozenset("A"))
    check("recovered resident", first.queue, EMPTY)
    result = [slot(actions, first.queue, live, pair) for pair in (first.tested, AB)]
    counts = [(s.delivered, len(s.queue)) for s in result]
    check("remember vs forget", counts, [(2, 0), (1, 1)])
    return {"remember": counts[0], "forget": counts[1]}


def two_slots(law):
    actions = matchings(COMPLETE)
    y = t = r = 0
    for live in law:
        first = slot(actions, EMPTY, live, frozenset("A"))
        last = slot(actions, first.queue, live, EMPTY if first.queue else AB)
        drain = len(last.queue)
        y += first.delivered + last.delivered + drain
        t += first.attempts + last.attempts + drain
        r += drain
    return {"Y": Q(y, len(law)), "T": Q(t, len(law)), "R": Q(r, len(law)),
            "residual": Q(t - 3 * y + r, len(law))}


def main():
    graphs = {}
    for g in (COMPLETE, PATH, SPLIT):
        expected = {"fixed_y": 1, "fixed_t": 3, "mean_rank": Q(5, 4) if g == SPLIT else Q(11, 8),
                    "rank_BC": 1 if g == SPLIT else 2}
        graphs[g] = graph_values(g)
        check(g, graphs[g], expected)
    output = {"graphs": {"/".join(g): v for g, v in graphs.items()}, "epochs": {}}
    for b in (8, 9, 10):
        result = boundary(COMPLETE, b, graphs[COMPLETE])
        check(f"path at b={b}", boundary(PATH, b, graphs[PATH]), result)
        summary, output["epochs"][b] = result
        check("common data", summary, output.setdefault("policies", summary))
    output["pair"] = forgotten_pair(COMPLETE)
    check("pair on path", forgotten_pair(PATH), output["pair"])
    iid, common = two_slots(MASKS), two_slots((EMPTY, ALL))
    check("independent", iid, {"Y": 2, "T": Q(21, 4), "R": Q(3, 4), "residual": 0})
    check("common bit", common, {"Y": 2, "T": 5, "R": Q(1, 2), "residual": Q(-1, 2)})
    output["two_slots"] = {"independent": iid, "common_bit": common}
    print(json.dumps(output, default=str, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Independent packet tests for the two-link estimator and blind prediction.

Run with Python 3. K denotes physical capacity. All costs count data attempts
including the forced drain. Separate tests leave the gate active after offers.
"""

import json
from fractions import Fraction
from itertools import product
from typing import NamedTuple


def learn(old, sample):
    # Integer tenths, rounding toward minus infinity even for a decrease.
    return old + (sample - old) // 10


def pressure(q, estimates):
    scores = [10 * q - 2 * e for e in estimates]
    best = scores.index(max(scores))
    return best if scores[best] > 0 else None


class Result(NamedTuple):
    slots: str
    drops: int
    backlog: int
    estimates: tuple
    cost: Fraction


def simulate(k, n, margin):
    """None uses pressure. A numerical margin selects the incumbent tree."""
    queue, dropped, delivered, trace = [], [], [], []
    estimates = [10, 12]
    attempts = 0
    for packet in range(n):
        (queue if len(queue) < k else dropped).append(packet)
        if margin is None:
            action = pressure(len(queue), estimates)
        else:
            saving = estimates[0] - estimates[1]
            action = int(saving >= max(1, margin))
        if action is None:
            trace.append("I")
            continue
        attempts += 1
        if action == 0:  # A never works. The penalty is one observation.
            trace.append("F")
            estimates[0] = learn(estimates[0], 50)
        else:
            trace.append("H")
            delivered.append(queue.pop(0))
            estimates[1] = learn(estimates[1], 10)
    backlog = len(queue)
    while queue:
        delivered.append(queue.pop(0))
        attempts += 1
    assert sorted(delivered + dropped) == list(range(n))
    assert delivered == sorted(delivered)
    assert attempts == len(delivered) + trace.count("F")
    return Result("".join(trace), len(dropped), backlog, tuple(estimates),
                  Fraction(attempts, len(delivered)))


def check_estimator():
    cases = gain = reversed_cost = 0
    for k in range(3, 17):
        for n in range(7, 65):
            p = simulate(k, n, None)
            t = simulate(k, n, 15)
            z = simulate(k, n, 0)
            assert p.slots == "IIF" + "H" * (n - 3)
            assert t.slots == "FFFFFF" + "H" * (n - 6)
            assert z.slots == "F" + "H" * (n - 1)
            assert (p.drops, t.drops, z.drops) == (max(0, 4 - k), max(0, 7 - k), 0)
            assert p.cost < t.cost and (p.drops < t.drops) == (k <= 6)
            if k == 3:
                assert z.drops < p.drops and z.cost < p.cost
            else:
                assert z.drops == p.drops and z.cost == p.cost
            assert p.estimates == (14, 10) and p.backlog == min(k - 1, 3)
            # Counterfactual recovery with perfect links but the same gate.
            q, e = p.backlog, list(p.estimates)
            for _ in range(64):
                action = pressure(q, e)
                if action is not None:
                    q -= 1
                    e[action] = learn(e[action], 10)
            assert q == 2 and pressure(q, e) is None
            cases += 1
            gain += int(p.drops < t.drops)
            reversed_cost += int(z.cost < p.cost)
    for k in (1, 2):
        assert simulate(k, 7, None).slots == "I" * 7
    return {"capacity_length_pairs": cases, "pressure_wins_both": gain,
            "zero_margin_tree_wins_both": reversed_cost, "retained_gate_residual": 2}


def check_gate():
    closed = reopened = never = max_wait = 0
    for q in range(1, 17):
        for initial in range(10, 101):
            e = initial
            if pressure(q, [e]) is not None:
                continue
            closed += 1
            # Without arrivals or observations the closed state is absorbing.
            for _ in range(64):
                action = pressure(q, [e])
                if action is not None:
                    e = learn(e, 10)
                assert e == initial and action is None
            # Successful side observations update the estimate at fixed q.
            updates = 0
            while pressure(q, [e]) is None and e > 10:
                new = learn(e, 10)
                assert 10 <= new < e
                e = new
                updates += 1
            assert (pressure(q, [e]) is not None) == (q >= 3)
            if q >= 3:
                reopened += 1
                max_wait = max(max_wait, updates)
            else:
                assert e == learn(e, 10) == 10
                never += 1
    return {"initially_closed": closed, "reopened_with_side_samples": reopened,
            "permanently_closed": never, "largest_reopening_sample_count": max_wait}


def replay(k, failures):
    waiting = lost = delivered = attempts = 0
    for failure in failures:
        if waiting == k:
            lost += 1
        else:
            waiting += 1
        attempts += 1
        if not failure:
            waiting -= 1
            delivered += 1
    # The forced drain succeeds once per resident.
    return lost, delivered + waiting, attempts + waiting


def check_blind():
    """Each bit labels a node in the tree of past working-link histories.
    Deterministic past actions can be reconstructed from those histories.
    """
    policy_counts = {}
    paths = 0
    for n in range(1, 5):
        words = list(product((0, 1), repeat=n))
        outcomes = [tuple(replay(k, w) for k in range(1, n + 2)) for w in words]
        baseline = sorted(outcomes)
        policy_counts[n] = 1 << (len(words) - 1)
        for rule in range(policy_counts[n]):
            errors = []
            for truth in words:
                node, code = 1, 0
                for link in truth:
                    action = (rule >> (node - 1)) & 1
                    code = 2 * code + (action ^ link)
                    node = 2 * node + link
                errors.append(code)
                paths += 1
            assert sorted(errors) == list(range(len(words))), (n, rule)
            assert sorted(outcomes[j] for j in errors) == baseline
    # L=4,K=2, pooled over all equally likely words.
    dropped, delivered, attempts = map(sum, zip(*(result[1] for result in outcomes)))
    assert (dropped, delivered, attempts) == (10, 54, 86)
    return {"policies_by_length": policy_counts, "policy_truth_pairs": paths,
            "L4_K2_expected_losses": str(Fraction(dropped, len(words))),
            "L4_K2_pooled_cost": str(Fraction(attempts, delivered))}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    print(json.dumps({"estimator": check_estimator(), "gate": check_gate(),
                      "blind": check_blind()}, sort_keys=True, indent=2))

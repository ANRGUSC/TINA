#!/usr/bin/env python3
"""Paired two-hop stress test. Standard-library Python 3.9+.

python3 network.py           # run and print pooled measurements
python3 network.py --write   # also write network-results.json beside this script
python3 network.py --check   # recompute and compare every archived field

S sends to A or B. Each relay sends to D. A frame has three serial,
collision-free data slots in order S, A, B. An ACK is MAC success before
receiver admission, so an ACKed packet can encounter a full relay.
Queue counts suffice for these aggregate metrics because there are no
packet deadlines, packet-dependent loss probabilities or retry caps.

Moeller et al., IPSN 2010, Eq. (5), sections 4.1-4.5, 5.2:
https://anrg.usc.edu/www/papers/IPSN10_Moeller_Sridharan_Krishnamachari_Gnawali.pdf
Gnawali et al., SenSys 2009, sections 3.1-4.3:
https://graphics.stanford.edu/courses/cs321/Private/Readings/sensys09-ctp.pdf

BCP and CTP below name controlled decision rules. This experiment omits
floating queues and null packets, TinyOS retry timing, the four-bit estimator,
adaptive beaconing, interference and loop repair. Queue and path information
travel through the same idealized delayed reporting channel. It costs no
data slots, as do the explicitly counted control probes. These assumptions
let us vary report delay independently of the link process.
"""
import argparse
from collections import deque
import json
from math import sqrt
from pathlib import Path
from random import Random
import re
from statistics import mean, stdev

ARCHIVE = Path(__file__).with_name("network-results.json")
FRAMES = 6144
SEEDS = tuple(range(1, 13))
BLOCKS = ("alt", 1, 8, 64)
AGES = (0, 8, 32)
CAPACITY = 16
LOAD = 0.95
FIRST_HOP = 0.96
PROBE_CHANCE = 1 / 8
PRIOR = 0.8
FLOOR = 0.2
V = 2
MARGIN = 1.5
PROFILES = {                     # (A->D, B->D) in states 0 and 1
    "complementary": ((0.99, 0.02), (0.02, 0.99)),
    "common":        ((0.02, 0.02), (0.99, 0.99)),
    "strong_A":      ((0.99, 0.02), (0.90, 0.99)),
}
POLICIES = ("BCP", "CTP", "CTP0", "CTPbit")
EDGES = ("SA", "SB", "AD", "BD")
NODES = ("S", "A", "B")


def state_trace(seed, block):
    """Order equally many blocks of each state randomly, then rotate.

    Adjacent identical blocks can merge. Numeric parameters denote block
    sizes rather than realized runs. The separate "alt" stress alternates
    every frame with initial phase balanced independently of tie preference.
    """
    if block == "alt":
        phase = (seed // 2) % 2
        return [phase, 1 - phase] * (FRAMES // 2)
    if FRAMES % (2 * block):
        raise ValueError("a balanced trace requires an even number of blocks")
    state_rng = Random(seed).random
    n = FRAMES // block
    indices = sorted(range(n), key=lambda _: state_rng())
    labels = [0] * n
    for k in indices[:n // 2]:
        labels[k] = 1
    states = [s for s in labels for _ in range(block)]
    shift = int(state_rng() * block)
    return states[shift:] + states[:shift]


def make_trace(seed, block, profile):
    """Pair arrivals, probe times and link draws across every configuration."""
    states = state_trace(seed, block)
    if sum(states) * 2 != FRAMES:
        raise ArithmeticError("unbalanced trace")
    changes = sum(a != b for a, b in zip(states, states[1:]))
    draw = Random(76532 + seed).random
    frames = []
    for state in states:
        a, b = PROFILES[profile][state]
        # Draw all potential data outcomes regardless of which links will send.
        probe = None
        if draw() < PROBE_CHANCE:
            probe = (draw() < FIRST_HOP, draw() < FIRST_HOP, draw() < a, draw() < b)
        arrival = draw() < LOAD
        outcomes = (draw() < FIRST_HOP, draw() < FIRST_HOP, draw() < a, draw() < b)
        frames.append((arrival, outcomes, probe))
    return frames, changes


def simulate(frames, policy, age, tie):
    """Return integer counters for an empty-start, fixed-horizon run."""
    if policy not in POLICIES or age < 0 or tie not in (0, 1):
        raise ValueError("invalid routing parameters")
    bp = policy == "BCP"
    bit = policy == "CTPbit"
    margin = 0 if policy == "CTP0" else MARGIN
    queue, drops, holds = [0] * 3, [0] * 3, [0] * 3
    tx, ack = [0] * 4, [0] * 4
    rate, etx = [PRIOR] * 4, [1 / PRIOR] * 4
    history = deque(maxlen=age + 1)
    generated = changes = 0
    parent = None

    def observe(e, ok):
        # ACKs per attempted slot estimate saturated service rate.
        # Both rules use the same clipped reciprocal for link ETX.
        p = rate[e] = 0.9 * rate[e] + 0.1 * ok
        etx[e] = 1 / (p if p > FLOOR else FLOOR)

    for arrival, channel, probe in frames:
        if arrival:
            generated += 1
            if queue[0] == CAPACITY:
                drops[0] += 1
            else:
                queue[0] += 1

        # Before any data in t, publish a snapshot. At t the source sees
        # the snapshot from max(0, t-age). Current channel outcomes are hidden.
        if bp:
            history.append((queue[1], queue[2]))
        elif bit:
            history.append((etx[2], etx[3], 2*queue[1] >= CAPACITY, 2*queue[2] >= CAPACITY))
        else:
            history.append((etx[2], etx[3]))
        report = history[0]
        if queue[0]:
            if bp:
                a = (queue[0] - report[0] - V * etx[0]) * rate[0]
                b = (queue[0] - report[1] - V * etx[1]) * rate[1]
                e = tie if a == b else int(b > a)
                send = a > 0 or b > 0
            else:
                # Reconsider the parent on each opportunity, including retries.
                delta = (etx[0] + report[0]) - (etx[1] + report[1])
                e = tie if parent is None else parent
                if delta and (parent is None or abs(delta) >= margin):
                    e = int(delta > 0)
                send = True
                if bit:
                    # Sensitivity only. A half-full flag overrides ETX.
                    busy_a, busy_b = report[2], report[3]
                    if busy_a != busy_b:
                        e = int(busy_a)
                    send = not (busy_a and busy_b)
            if send:
                changes += parent is not None and e != parent
                parent = e
                tx[e] += 1
                ok = channel[e]
                observe(e, ok)
                if ok:
                    ack[e] += 1
                    queue[0] -= 1
                    if queue[e + 1] == CAPACITY:
                        drops[e + 1] += 1
                    else:
                        queue[e + 1] += 1
            else:
                holds[0] += 1

        for e in (2, 3):
            node = e - 1
            if not queue[node]:
                continue
            # D's backlog is zero and both estimated link rates are positive.
            if bp and queue[node] <= V * etx[e]:
                holds[node] += 1
                continue
            tx[e] += 1
            ok = channel[e]
            observe(e, ok)
            if ok:
                ack[e] += 1
                queue[node] -= 1
        # Independent probes keep unselected routes observable to both rules.
        # Each estimate is local to the transmitting node. Remote ETX is delayed.
        if probe is not None:
            for e, ok in enumerate(probe):
                observe(e, ok)

    delivered = ack[2] + ack[3]
    if not (generated == sum(ack[:2]) + drops[0] + queue[0]
            and all(ack[i] == ack[i+2] + drops[i+1] + queue[i+1] for i in (0, 1))
            and generated == delivered + sum(drops) + sum(queue)
            and all(0 <= q <= CAPACITY for q in queue)
            and all(0 <= a <= t for a, t in zip(ack, tx))
            and sum(tx[:2]) + holds[0] <= len(frames)
            and all(tx[i+1] + holds[i] <= len(frames) for i in (1, 2))):
        raise ArithmeticError("queue or service accounting failed")
    return [generated, delivered, *drops, *queue, *tx, *ack, *holds, changes]


COLUMNS = (
    "generated", "delivered", "drop_S", "drop_A", "drop_B", "end_S", "end_A", "end_B",
    "tx_SA", "tx_SB", "tx_AD", "tx_BD", "ack_SA", "ack_SB", "ack_AD", "ack_BD",
    "hold_S", "hold_A", "hold_B", "next_hop_changes",
)


def pool(rows):
    counts = dict(zip(COLUMNS, map(sum, zip(*rows))))
    generated, delivered = counts["generated"], counts["delivered"]
    drops = sum(counts["drop_" + node] for node in NODES)
    end = sum(counts["end_" + node] for node in NODES)
    tx = sum(counts["tx_" + e] for e in EDGES)
    if not generated or not delivered:
        raise ArithmeticError("undefined ratio in stress grid")
    counts.update(tail_drops=drops, resident=end, other_losses=0, attempts=tx,
                  drop_fraction=round(drops / generated, 9),
                  resident_fraction=round(end / generated, 9),
                  delivery_fraction=round(delivered / generated, 9),
                  attempts_per_delivery=round(tx / delivered, 9))
    return counts


def paired(left, right):
    """Across matched seeds, count strict wins using exact integer products."""
    signs = [0, 0, 0, 0, 0]  # both lower, both higher, drop lower, cost lower, any tie
    dd, dc = [], []
    for a, b in zip(left, right):
        if a[0] != b[0]:
            raise ArithmeticError("unpaired arrivals")
        d = sum(a[2:5]) - sum(b[2:5])
        t = sum(a[8:12]) * b[1] - sum(b[8:12]) * a[1]
        if not d or not t:
            signs[4] += 1
        elif d < 0:
            signs[0 if t < 0 else 2] += 1
        else:
            signs[1 if t > 0 else 3] += 1
        dd.append(d / a[0])
        dc.append(t / (a[1] * b[1]))
    return [*signs, round(mean(dd), 9), round(stdev(dd) / sqrt(len(dd)), 9),
            round(mean(dc), 9), round(stdev(dc) / sqrt(len(dc)), 9)]


def case(profile, block):
    by_rule = {f"{p}@{age}": [] for p in POLICIES for age in AGES}
    switches, probes = [], []
    for seed in SEEDS:
        frames, n = make_trace(seed, block, profile)
        switches.append(n)
        probes.append(4 * sum(row[2] is not None for row in frames))
        for policy in POLICIES:
            for age in AGES:
                by_rule[f"{policy}@{age}"].append(simulate(frames, policy, age, seed % 2))
    pairs = {}
    for tree in POLICIES[1:]:
        for q_age, path_age in [(age, age) for age in AGES] + [(0, 32), (32, 0)]:
            b, t = f"BCP@{q_age}", f"{tree}@{path_age}"
            pairs[b + " vs " + t] = paired(by_rule[b], by_rule[t])
    return dict(profile=profile, block=block,
                state_changes_per_frame=round(mean(switches) / (FRAMES - 1), 9),
                state_changes_by_seed=switches, probe_attempts_by_seed=probes,
                pooled={key: pool(rows) for key, rows in by_rule.items()},
                paired=pairs, runs=by_rule)


def experiment():
    config = dict(frames=FRAMES, seeds=list(SEEDS), capacity_per_node=CAPACITY,
                  arrival_probability=LOAD, first_hop_success=FIRST_HOP,
                  state_probabilities={key: [list(s) for s in pair] for key, pair in PROFILES.items()},
                  block_sizes=list(BLOCKS), state_duty_factor=0.5, report_ages=list(AGES),
                  probe_probability_per_frame=PROBE_CHANCE,
                  service_prior=PRIOR, etx_probability_floor=FLOOR,
                  ewma_retained=0.9, penalty=V, path_switch_margin=MARGIN)
    return dict(
        config=config,
        interpretation=[
            "Synthetic decision rules on S->(A,B)->D. Each state lists (AD,BD) success probabilities.",
            "Numeric blocks are shuffled in equal state counts. The alt pattern changes state every frame.",
            "A key ending in @d uses a d-frame-old pre-service report or the initial snapshot during startup.",
            "BCP requires a positive pressure weight. CTP uses sticky path ETX. CTP0 removes hysteresis.",
            "CTPbit adds a delayed half-full flag to CTP, avoids flagged parents and waits if both are flagged.",
            "Even seeds break initial ties toward A, odd toward B. Trees retain their last choice on later ties.",
            "Runs start empty and end without draining. Tail drops reject arrivals at full queues. Other losses are zero.",
            "Attempts count every data transmission in the horizon, including failures and work on undelivered packets.",
            "Probe attempts, ACKs and free reports are excluded from data attempts. Reports arrive every frame.",
            "Pooled rates are ratios of sums. Paired means and SEs use differences of individual seed ratios.",
            "Within each case runs, probes and state changes are in seed order. Paired signs compare BCP to the tree.",
        ],
        run_columns=list(COLUMNS),
        paired_columns=["BCP_both_lower", "tree_both_lower", "BCP_drop_lower_cost_higher",
                        "BCP_cost_lower_drop_higher", "any_tie", "mean_drop_difference",
                        "se_drop_difference", "mean_cost_difference", "se_cost_difference"],
        cases=[case(profile, block) for profile in PROFILES for block in BLOCKS],
    )


def self_test():
    success = [(1, (1, 1, 1, 1), None)]
    # No current outcome can enter a choice. A fresh CTP path can send in
    # both slots immediately. BCP first has to establish a positive gradient.
    if simulate(success, "CTP", 0, 0)[8:12] != [1, 0, 1, 0]:
        raise AssertionError("two-hop delivery")
    if simulate(success * 2, "BCP", 0, 0)[5:8] != [2, 0, 0]:
        raise AssertionError("positive-weight hold")
    blocked = [(1, (0, 0, 1, 1), None)] * (CAPACITY + 8)
    row = simulate(blocked, "CTP", 32, 0)
    if not (row[2] == 8 and row[5] == CAPACITY and row[8] and row[9]):
        raise AssertionError("local failed ACKs must trigger a switch despite stale reports")
    full = [(1, (1, 1, 0, 0), None)] * (CAPACITY + 3)
    row = simulate(full, "CTP", 32, 0)
    if row[3] != 3 or row[6] != CAPACITY or row[12] != len(full):
        raise AssertionError("relay tail drops after MAC acknowledgement")
    if not simulate(full, "CTP", 0, 0)[9]:
        raise AssertionError("fresh reports must reveal failed downstream ACKs")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true", help="replace the adjacent results JSON")
    group.add_argument("--check", action="store_true", help="verify all saved measurements")
    args = parser.parse_args()
    self_test()
    result = experiment()
    if args.check:
        if json.loads(ARCHIVE.read_text(encoding="utf-8")) != result:
            raise SystemExit("FAIL: recomputation differs from the archived results")
        print("PASS: microtests, conservation checks and archived results agree")
        return
    if args.write:
        # Keep each numeric seed record on a single line for inspection.
        data = json.dumps(result, indent=2, allow_nan=False)
        data = re.sub(r"\[[\s\d+.,eE-]+\]", lambda m: " ".join(m[0].split()), data)
        ARCHIVE.write_text(data + "\n", encoding="utf-8")
    print("profile         block   age       BCP          CTP          CTP0         CTPbit")
    print("Each policy shows tail drops (%) and all data attempts per sink delivery.")
    for c in result["cases"]:
        for d in AGES:
            print(f"{c['profile']:16s}{str(c['block']):>4s}  {d:4d}", end="")
            for p in POLICIES:
                r = c["pooled"][f"{p}@{d}"]
                print(f"  {100*r['drop_fraction']:6.2f} {r['attempts_per_delivery']:5.3f}", end="")
            print()


if __name__ == "__main__":
    main()

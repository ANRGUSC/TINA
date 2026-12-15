"""Paired packet experiment for a collection diamond. Python 3.10+, no dependencies.

See tree_anchors.py for five small runs. A tape is immutable and indexed by
frame, never by the number or order of actions. Its mask is for audit only.
"""
from collections import Counter, deque
from random import Random
from typing import NamedTuple

from network import EDGES, NODES
from tree_kernel import Estimate, Timer, choose_queue, choose_tree

if EDGES != ("SA", "SB", "AD", "BD") or NODES != ("S", "A", "B"):
    raise ValueError("network edge or turn order changed")


class Frame(NamedTuple):
    arrival: int
    outcomes: tuple       # potential data ACKs in EDGES order
    controls: tuple       # potential reception at S from A and B
    mask: tuple           # hidden probability states in EDGES order


def _prob(x):
    if not 0 <= x <= 1:
        raise ValueError("probabilities must be in [0,1]")
    return x


def _vector(x, size):
    if isinstance(x, (int, float)):
        x = (x,) * size
    if len(x) != size:
        raise ValueError("wrong number of probabilities")
    return tuple(map(_prob, x))


def _bits(row, size):
    if len(row) != size or any(x not in (0, 1) for x in row):
        raise ValueError("wrong bit vector")
    return tuple(map(int, row))


def tape(n, seed, *, load=.95, p=((.96, .96), (.96, .96), (.02, .99), (.02, .99)),
         r=.125, fresh=.5, clock="independent", reverse=None,
         arrivals=None, masks=None, outcomes=None, controls=None):
    """p[e][bit] is an ACK probability. r and fresh are scalars or four-vectors.

    Start fresh. At each subsequent frame redraw a state bit with probability r,
    using Bernoulli(fresh) for its replacement. 'common' shares the redraw flag
    only. 'complementary' also pairs fresh exit bits as (x,1-x). Reverse draws
    have the entrance probabilities unless given a constant scalar or pair.
    Row overrides are complete frame-indexed sequences. They consume no RNG.
    """
    if n <= 0 or len(p) != 4 or clock not in ("independent", "common", "complementary"):
        raise ValueError("invalid tape length, probabilities or clock")
    for script in (arrivals, masks, outcomes, controls):
        if script is not None and len(script) != n:
            raise ValueError("one script entry required per frame")
    load = _prob(load)
    p = tuple(_vector(pair, 2) for pair in p)
    r, fresh = _vector(r, 4), _vector(fresh, 4)
    if clock != "independent" and len(set(r)) != 1:
        raise ValueError("shared flags require a common redraw probability")
    if clock == "complementary" and fresh[2] + fresh[3] != 1:
        raise ValueError("paired exit bits require complementary probabilities")
    if reverse is not None:
        reverse = _vector(reverse, 2)
    flag, bit, offer, data, back = (
        Random(f"tree/{seed}/{name}").random
        for name in ("flags", "bits", "offers", "data", "reverse"))
    state, frames = [0] * 4, []
    for t in range(n):
        flags = [flag() < x for x in r]
        new = [int(bit() < x) for x in fresh]
        if clock == "complementary":
            new[3] = 1 - new[2]
        for i in range(4):
            if not t or flags[i if clock == "independent" else 0]:
                state[i] = new[i]
        mask = tuple(state) if masks is None else _bits(masks[t], 4)
        probs = tuple(pair[b] for pair, b in zip(p, mask))
        arrival = int(offer() < load)
        acks = tuple(int(data() < x) for x in probs)
        heard = tuple(int(back() < x) for x in (reverse or probs[:2]))
        if arrivals is not None:
            arrival = arrivals[t]
            if not isinstance(arrival, int) or arrival < 0:
                raise ValueError("arrivals must be nonnegative integer counts")
        if outcomes is not None:
            acks = _bits(outcomes[t], 4)
        if controls is not None:
            heard = _bits(controls[t], 2)
        frames.append(Frame(arrival, acks, heard, mask))
    return tuple(frames)


def simulate(frames, policy="tree", *, K=16, R=30, W=5, gain=1, mode="retain",
             failure=50, B=3, margin=15, inclusive=False, V=2, Wq=None, modeq=None,
             delay=1, lo=None, hi=None, jitter=None, reset=None, calendar=None,
             seed=0, tie=0, direct=False, initial=(10, 10, 10, 10), trace=False):
    """Empty start, finite horizon, no drain. Frame t uses turns S, A, B.

    Advertising consumes a relay turn even with an empty queue or lost beacon.
    Calendar rows (A,B) override the timers. reset=0 disables change resets.
    Delay is in frames from a relay turn to the start of a later frame.
    'full' sees current backlogs for free and has no control traffic.
    'direct' makes A and B sinks. Each packet is tagged by birth and serial.
    Delays count both endpoint frames. No deliveries gives None for price/delay.
    """
    if policy not in ("tree", "local", "full") or tie not in (0, 1):
        raise ValueError("unknown sender or initial parent")
    if not frames or min(K, R, delay) < 1 or any(type(x) is not int for x in (K, R, delay)):
        raise ValueError("positive horizon, integer capacity, retry cap and delay required")
    tree = policy == "tree"
    signal = not direct and policy != "full"
    if calendar is not None and (not signal or len(calendar) != len(frames)):
        raise ValueError("calendar needs one row per frame and a signalling policy")
    if not tree:
        W = W if Wq is None else Wq
        mode = mode if modeq is None else modeq
    lo = (4 if tree else 8) if lo is None else lo
    hi = (16000 if tree else 8) if hi is None else hi
    jitter = tree if jitter is None else jitter
    reset = (20 if tree else 0) if reset is None else reset
    if direct and len(initial) == 2:
        initial = (*initial, 10, 10)
    if len(initial) != 4 or reset < 0:
        raise ValueError("invalid initial estimates or reset threshold")
    links = [Estimate(e=x, W=W, gain=gain, mode=mode, failure=failure, B=B) for x in initial]
    timers = [Timer(lo, hi, 2*seed + i, jitter) for i in range(2)] if signal and calendar is None else []
    q = [deque() for _ in NODES]
    tx, ack = [0]*4, [0]*4
    tail, cap, holds = [0]*3, [0]*3, [0]*3
    seq, lost, rx, resets = [0]*2, [0]*2, [0]*2, [0]*2
    reports = [10, 10] if tree and not direct else [0, 0]
    previous = list(initial[2:]) if tree else [0, 0]
    inbox = deque()
    parent = tie
    changes = offered = 0
    last_data_t = None
    delays = Counter()
    log = []

    def admit(j, born, serial):
        if len(q[j]) == K:
            tail[j] += 1
        else:
            q[j].append((born, serial, 0))

    def attempt(j, edge):
        nonlocal last_data_t
        last_data_t = t
        born, serial, used = q[j][0]
        tx[edge] += 1
        ok = bool(frame.outcomes[edge])
        links[edge].data(ok)
        if trace:
            row["data"].append([EDGES[edge], serial, used+1, int(ok)])
        if ok:
            ack[edge] += 1
            q[j].popleft()
            if j or direct:
                delays[t-born+1] += 1
            else:
                admit(edge+1, born, serial)
        elif used+1 == R:
            q[j].popleft()
            cap[j] += 1
        else:
            q[j][0] = (born, serial, used+1)

    for t, frame in enumerate(frames):
        if trace:
            row = dict(t=t, incoming=[], data=[], beacons=[])
        while inbox and inbox[0][0] == t:
            _, i, number, value = inbox.popleft()
            reports[i] = value
            links[i].hear(number)
            rx[i] += 1
            if trace:
                row["incoming"].append([NODES[i+1], number, value])
        for _ in range(frame.arrival):
            offered += 1
            admit(0, t, offered)
        if policy == "full" and not direct:
            reports = [len(q[1]), len(q[2])]
        if trace:
            row.update(before=list(map(len, q)), reports=reports.copy(),
                       estimates=[x.e for x in links])
        if q[0]:
            costs = [links[0].e, links[1].e]
            if tree:
                choice = choose_tree([a+b for a, b in zip(costs, reports)], parent, margin, inclusive)
            else:
                choice = choose_queue(len(q[0]), reports, costs, V, tie)
            if choice is None:
                holds[0] += 1
            else:
                if choice != parent:
                    changes += 1
                    if tree:
                        links[choice].clear()
                parent = choice
                attempt(0, choice)

        if not direct:
            scheduled = None if calendar is None else _bits(calendar[t], 2)
            for i in (0, 1):
                j, edge = i+1, i+2
                if signal:
                    value = links[edge].e if tree else len(q[j])
                    if scheduled is None:
                        if reset and abs(value-previous[i]) >= reset:
                            timers[i].reset(t)
                            resets[i] += 1
                        previous[i] = value
                        due = timers[i].due(t)
                    else:
                        due = scheduled[i]
                    if due:
                        seq[i] += 1
                        ok = frame.controls[i]
                        if ok:
                            inbox.append((t+delay, i, seq[i], value))
                        else:
                            lost[i] += 1
                        if trace:
                            row["beacons"].append([NODES[j], seq[i], value, int(ok)])
                        continue
                if q[j]:
                    if not tree and choose_queue(len(q[j]), [0], [links[edge].e], V, 0) is None:
                        holds[j] += 1
                    else:
                        attempt(j, edge)
        if trace:
            row.update(after=list(map(len, q)), end_estimates=[x.e for x in links],
                       end_parent=NODES[parent+1], tail=tail.copy(), cap=cap.copy())
            log.append(row)

    n = len(frames)
    end = list(map(len, q))
    delivered = sum(delays.values())
    incoming = [offered, 0, 0] if direct else [offered, *ack[:2]]
    outgoing = [sum(ack[:2]), *ack[2:]]
    used = [sum(tx[:2]), tx[2]+seq[0], tx[3]+seq[1]]
    pending = [seq[i]-lost[i]-rx[i] for i in (0, 1)]
    for j in range(3):
        if (incoming[j] != outgoing[j]+tail[j]+cap[j]+end[j] or
                end[j] > K or used[j]+holds[j] > n):
            raise ArithmeticError(f"packet or turn accounting at {NODES[j]}")
    if (offered != delivered+sum(tail)+sum(cap)+sum(end) or
            delivered != (sum(ack[:2]) if direct else sum(ack[2:])) or
            any(a > b for a, b in zip(ack, tx)) or sum(pending) != len(inbox)):
        raise ArithmeticError("end-to-end or message accounting")
    attempts = sum(tx)+sum(seq)
    total_delay = sum(k*v for k, v in delays.items())
    result = dict(frames=n, offered=offered, delivered=delivered, delivered_rate=delivered/n,
                  delivery_fraction=delivered/offered if offered else None,
                  tail=tail, cap=cap, end=end, tail_drops=sum(tail), cap_drops=sum(cap),
                  resident=sum(end), tx=tx, ack=ack, holds=holds, changes=changes,
                  control_tx=seq, control_rx=rx, control_lost=lost, pending=pending,
                  resets=resets, data_attempts=sum(tx), control_attempts=sum(seq),
                  end_reports=reports, end_estimates=[x.e for x in links],
                  pending_reports=[list(msg) for msg in inbox], last_data_t=last_data_t,
                  attempts=attempts, attempts_per_delivery=attempts/delivered if delivered else None,
                  delay_hist={str(k): v for k, v in sorted(delays.items())},
                  delay_sum=total_delay, mean_delay=total_delay/delivered if delivered else None)
    if trace:
        result["trace"] = log
    return result


def checks():
    """Small boundary cases using the same engine as the paired runs."""
    # Failure number two exhausts the budget even after a switch.
    f = tape(2, 9, arrivals=[1, 0], p=(0, 0, 1, 1))
    a = simulate(f, direct=True, W=1, mode="legacy", margin=0, R=2)
    assert a["tx"] == [1, 1, 0, 0] and a["cap"] == [1, 0, 0]
    assert a["attempts_per_delivery"] is None
    # A successful first-hop ACK can still be a loss at a full relay.
    f = tape(2, 1, load=1, p=(1, 1, 0, 0))
    a = simulate(f, K=1)
    assert a["ack"][0] == 2 and a["tail"] == [0, 1, 0]
    # Each idle relay advertises. Delay and loss matter even at the horizon.
    f = tape(2, 4, load=0, reverse=(0, 1))
    a = simulate(f, lo=1, hi=1, jitter=False)
    assert a["control_lost"] == [2, 0] and a["pending"] == a["control_rx"] == [0, 1]
    assert a["attempts"] == 4 and a["delivered"] == 0
    # A common schedule charges the same control traffic on both paths.
    f = tape(256, 3, p=((.85, .98), (.85, .98), (.02, .98), (.02, .98)))
    pair = {s: simulate(f, s, lo=8, hi=8, jitter=False, reset=0) for s in ("tree", "local")}
    assert all(x["control_attempts"] == 64 for x in pair.values())
    assert f == tape(256, 3, p=((.85, .98), (.85, .98), (.02, .98), (.02, .98)))
    return {"status": "pass", "paired": pair}


if __name__ == "__main__":
    import json
    print(json.dumps(checks(), sort_keys=True, allow_nan=False))

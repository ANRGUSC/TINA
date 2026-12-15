"""Paired, finite-horizon tests for tree-sweep.md. Python 3.10+, standard library.

No tuning on these seeds. The twelve short tapes exclude the anchors (1..12)
and pilots (201+). The first six are continued for the long tests. All results
are from tree_sim, including the paid transmissions after a permanent stop.
"""
import argparse
import json
from collections import Counter
from itertools import product

from tree_sim import simulate, tape

SEEDS = tuple(range(101, 113))
P = ((.85, .98), (.85, .98), (.02, .98), (.02, .98))
SHORT, LONG, EXTENDED = 2048, 30720, 122880
MEANS = (1, 2, 4, 8, 32, 128, 320, 1920, 3840)
GRID = (1, 2, 8, 32, 1920)
WINDOWS = (1, 5, 16)
PERIODS = (4, 8, 32)
BASE = dict(K=16, R=30, W=5, gain=1, mode="retain", B=3, V=2,
            margin=15, delay=1, failure=50)
PIN = dict(lo=4, hi=16000, jitter=True, reset=20)
PAPER = dict(R=33, B=2)
FAST = dict(Wq=1, modeq="legacy")


def periodic(period):
    return dict(lo=period, hi=period, jitter=False, reset=0)


def design(n, clock, m):
    """Profiles within a cell share the same tape and tie choice."""
    senders = dict(T=("tree", PIN), Q=("local", periodic(8)),
                   Q1=("local", periodic(8) | FAST), F=("full", {}))
    if clock == "independent":
        senders.update(F1=("full", FAST), T0=("tree", PIN | dict(reset=0)),
                       TP=("tree", PAPER | PIN | dict(lo=2, hi=115200, inclusive=True)),
                       QP=("local", PAPER | periodic(8)),
                       Tf=("tree", PIN | dict(mode="fixed")),
                       Qf=("local", periodic(8) | dict(mode="fixed")))
    pairs = [(t, q) for t, q in [("T", "Q"), ("T", "Q1"), ("T", "F"),
                                  ("TP", "QP"), ("Tf", "Qf"), ("T", "Qf"),
                                  ("T0", "Q"), ("T", "F1")] if t in senders and q in senders]
    if n == SHORT:
        grid = (product(WINDOWS, PERIODS) if clock == "independent" and m in GRID
                else [(5, 8)])
        for w, period in grid:
            suffix = f"{w}.{period}"
            opts = periodic(period) | dict(W=w)
            t, q = "T"+suffix, "Q"+suffix
            senders[t] = ("tree", opts)
            if (w, period) == (5, 8):
                q = "Q"
            else:
                senders[q] = ("local", opts)
            pairs.append((t, q))
    return senders, pairs


def stopped(x, policy):
    """Sufficient certificate of no future data, even if every ACK would succeed."""
    if policy == "tree":
        return False
    # At e >= 80 an exit cannot transmit at *any* occupancy. A second
    # certificate also covers lower estimates protected by high queue reports.
    q, e = x["end"][1:], x["end_estimates"][2:]
    reports = [] if policy == "full" else x["end_reports"] + [m[-1] for m in x["pending_reports"]]
    return min(q + reports) >= 14 and all(10*y <= 2*z for y, z in zip(q, e))


def observe(frames, k, policy, options):
    x = simulate(frames, policy, seed=k, tie=k % 2, **(BASE | options))
    x["certified"] = int(stopped(x, policy))
    x["both_exits_blocked"] = int(policy != "tree" and min(x["end_estimates"][2:]) >= 80)
    x["trailing_idle"] = len(frames) - (x["last_data_t"] + 1 if x["last_data_t"] is not None else 0)
    x["reset_count"] = sum(x["resets"])
    x["control_losses"] = sum(x["control_lost"])
    assert x["attempts"] == x["data_attempts"] + x["control_attempts"]
    assert x["offered"] == x["delivered"] + x["tail_drops"] + x["cap_drops"] + x["resident"]
    if policy == "full":
        assert x["control_attempts"] == 0
    elif options["lo"] == options["hi"]:
        assert x["control_attempts"] == 2*(len(frames)//options["lo"])
    if policy != "tree" and options.get("modeq", options.get("mode")) in ("fixed", "legacy"):
        assert max(x["end_estimates"][2:]) <= 50 and not x["certified"]
    return x


def ratio(a, b):
    return round(a / b, 7) if b else None


COUNTS = ("frames", "offered", "delivered", "attempts", "control_attempts", "control_losses",
          "reset_count", "delay_sum", "tail_drops", "cap_drops", "resident", "certified",
          "both_exits_blocked", "trailing_idle")


def pool(rows, detail):
    totals = {s: sum(x[s] for x in rows) for s in COUNTS}
    d, f, a, c = (totals[k] for k in ("delivered", "frames", "attempts", "control_attempts"))
    hist = Counter()
    for x in rows:
        hist.update({int(k): v for k, v in x["delay_hist"].items()})
    assert sum(hist.values()) == d
    count, p95 = 0, None
    for delay in sorted(hist):
        count += hist[delay]
        if 20*count >= 19*d:
            p95 = delay
            break
    result = totals | dict(rate=ratio(d, f), price=ratio(a, d), data_price=ratio(a-c, d),
                           delay=ratio(totals["delay_sum"], d), p95=p95,
                           frames_per_beacon_per_relay=ratio(2*f, c),
                           stock=ratio(totals["resident"], len(rows)))
    if detail:
        result["by_seed"] = [{k: x[k] for k in COUNTS + ("end", "end_estimates", "end_reports",
                              "pending_reports", "tail", "cap")} for x in rows]
    return result


def compare(t, q):
    """Exact signs, always oriented so positive favors tree. Dashes are losses."""
    assert t["frames"] == q["frames"] and t["offered"] == q["offered"]
    a, b = t["delivered"], q["delivered"]
    diffs = [(a-b, t["frames"])]
    for k in ("attempts", "delay_sum"):
        diffs.append((a*q[k]-b*t[k], a*b))
    signs = "".join("?" if not den else "+" if num > 0 else "-" if num < 0 else "="
                    for num, den in diffs)
    return signs, [ratio(num, den) for num, den in diffs]


def paired(tree, queue, totals, detail):
    pairs = [compare(t, q) for t, q in zip(tree, queue)]
    signs, gaps = zip(*pairs)
    ranges = {}
    for name, values in zip(("rate", "price", "delay"), zip(*gaps)):
        v = [x for x in values if x is not None]
        ranges[name] = [min(v), max(v)] if v else None
    result = dict(signs=signs, tree_both=sum(s.startswith("++") for s in signs),
                  queue_both=sum(s.startswith("--") for s in signs), ranges=ranges,
                  pooled=compare(*totals)[0])
    if detail:
        result["gaps"] = gaps
    return result


def run(full=False, detail=False):
    cells = []
    for clock, means in [("independent", MEANS), ("common", (1, 8, 32, 1920))]:
        for m in means:
            horizons = [SHORT]
            if clock == "independent" and m in (32, 1920):
                horizons.append(LONG)
                if full:
                    horizons.append(EXTENDED)
            if full and ((clock == "independent" and m in (1, 2)) or
                         (clock == "common" and m in (32, 1920))):
                horizons.append(LONG)
            samples = {n: {} for n in horizons}
            for k in SEEDS:
                lengths = horizons if k in SEEDS[:6] else [SHORT]
                frames = tape(max(lengths), k, load=.95, p=P, fresh=.5, clock=clock, r=1/m)
                last = {}
                for n in lengths:
                    senders, _ = design(n, clock, m)
                    prefix = frames[:n]
                    for name, (policy, options) in senders.items():
                        x = observe(prefix, k, policy, options)
                        # Certified stops must persist through every longer prefix.
                        if name in last and last[name]["certified"]:
                            assert x["certified"]
                            for field in ("delivered", "data_attempts", "last_data_t"):
                                assert last[name][field] == x[field]
                        samples[n].setdefault(name, []).append(x)
                        last[name] = x
            for n in horizons:
                rows = samples[n]
                _, comparisons = design(n, clock, m)
                for t, q in comparisons:
                    if "." in t:  # periodic matched pair
                        for a, b in zip(rows[t], rows[q]):
                            for key in ("control_tx", "control_rx", "control_lost"):
                                assert a[key] == b[key]
                totals = {a: pool(v, detail) for a, v in rows.items()}
                cells.append(dict(clock=clock, mean_frames=m, n=n,
                                  seeds=SEEDS if n == SHORT else SEEDS[:6],
                                  totals=totals,
                                  pairs={a+"/"+b: paired(rows[a], rows[b], (totals[a], totals[b]), detail)
                                         for a, b in comparisons}))
                if n == SHORT and len(horizons) > 1:
                    cells[-1]["continued_subset"] = {a: pool(v[:6], False) for a, v in rows.items()
                                                      if "." not in a}
    verify(cells)
    return dict(status="pass", full=full, p=P, load=.95, fresh=.5, seconds_per_frame=1/32,
                base=BASE, signs="rate,price,delay: + tree, - queue, = tie, ? undefined",
                cells=cells)


def verify(cells):
    """Regression tests for these finite tapes, not predictions for new seeds."""
    lookup = {(x["mean_frames"], x["n"]): x for x in cells if x["clock"] == "independent"}
    for pair in ("T/Q", "T5.8/Q"):
        assert lookup[1, SHORT]["pairs"][pair]["queue_both"] == 12
        assert lookup[8, SHORT]["pairs"][pair]["tree_both"] == 12
    assert lookup[8, SHORT]["totals"]["Q"]["certified"] == 12
    assert lookup[8, SHORT]["totals"]["Q"]["both_exits_blocked"] == 6
    periods = lookup[2, SHORT]["pairs"]
    assert [periods[f"T1.{p}/Q1.{p}"]["pooled"][:2] for p in PERIODS] == ["+-", "++", "+-"]
    for m in (32, 1920):
        c = lookup[m, LONG]
        assert c["pairs"]["T/Q"]["tree_both"] == c["totals"]["Q"]["certified"] == 6
        if (m, EXTENDED) in lookup:
            assert c["totals"]["Q"]["delivered"] == lookup[m, EXTENDED]["totals"]["Q"]["delivered"]
    assert lookup[32, LONG]["pairs"]["T/Qf"]["queue_both"] == 6
    first = lookup[1920, SHORT]["continued_subset"]
    assert compare(first["T"], first["Q"])[0][:2] == "+-"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--detail", action="store_true", help="include seed counts and gaps")
    parser.add_argument("--full", action="store_true", help="add longer prefix checks")
    args = parser.parse_args()
    print(json.dumps(run(args.full, args.detail), sort_keys=True, allow_nan=False))

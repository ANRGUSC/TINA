"""Run the five collection-tree examples. Outputs compact, reproducible JSON."""
import json
from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "scripts" / "experiments"))
from tree_sim import simulate, tape


def legacy():
    f = tape(7, 1, load=1, p=(0, 1, 1, 1))
    common = dict(direct=True, K=3, initial=(10, 12), W=1, mode="legacy",
                  inclusive=True, trace=True)
    answer = {}
    for s, failures, losses in (("tree", 6, 4), ("local", 1, 1)):
        a = simulate(f, s, **common)
        rows = a["trace"]
        assert a["tx"][:2] == [failures, a["delivered"]]
        assert a["tail_drops"] == losses and a["resident"] == 2
        assert a["holds"][0] == (2 if s == "local" else 0)
        if s == "tree":
            assert [z["estimates"][0] for z in rows] == [10, 14, 17, 20, 23, 25, 27]
        path = [z["data"][0][0] if z["data"] else "-" for z in rows]
        assert path == (["SA"]*6 + ["SB"] if s == "tree" else ["-", "-", "SA"] + ["SB"]*4)
        # The earlier comparison adds two successful attempts as an explicit drain.
        answer[s] = dict(path=path, losses=losses, delivered=a["delivered"],
                         stock=a["resident"], with_drain=[a["attempts"]+2, a["delivered"]+2])
    return answer


def retained():
    f = tape(9, 1, arrivals=[1]+[0]*8, p=(0, 1, 1, 1))
    out = {}
    for mode in ("retain", "fixed"):
        a = simulate(f, "tree", direct=True, mode=mode, trace=True)
        out[mode] = [10] + [z["end_estimates"][0] for z in a["trace"]]
        if mode == "retain":
            assert a["tx"][:2] == [8, 1] and a["delay_hist"] == {"9": 1}
        else:
            assert a["tx"][:2] == [9, 0] and a["resident"] == 1
    assert out["retain"] == [10]*5 + [14, 18, 23, 28, 28]
    assert out["fixed"] == [10]*5 + [14]*5
    return out


def closed(a):
    # End of the frame. Include the old cache and every message in flight.
    q = a["end"][1:]
    return (min(q + a["end_reports"]) >= 14 and
            all(value >= 14 for _, _, _, value in a["pending_reports"]) and
            all(10*u <= 2*e for u, e in zip(q, a["end_estimates"][2:])))


def pooled(rows):
    keys = ("frames", "offered", "delivered", "tail_drops", "cap_drops", "resident",
            "control_attempts", "attempts", "delay_sum")
    out = {k: sum(x[k] for x in rows) for k in keys}
    d = out["delivered"]
    hist = Counter()
    for x in rows:
        hist.update({int(k): v for k, v in x["delay_hist"].items()})
    assert sum(hist.values()) == d
    total = 0
    for k in sorted(hist):
        total += hist[k]
        if 20*total >= 19*d:
            out["p95_delay"] = k
            break
    out.update(rate=out["delivered"]/out["frames"], price=out["attempts"]/d,
               mean_delay=out["delay_sum"]/d)
    return out


def paired(r, winner):
    p = ((.85, .98), (.85, .98), (.02, .98), (.02, .98))
    runs = {"tree": [], "local": []}
    for seed in range(1, 13):
        f = tape(2048, seed, p=p, r=r, load=.95)
        for s in runs:
            a = simulate(f, s, lo=8, hi=8, jitter=False, reset=0, seed=seed, tie=seed%2)
            assert a["delivered"] and a["control_tx"] == [256, 256]
            runs[s].append(a)
        a, b = runs[winner][-1], runs["local" if winner == "tree" else "tree"][-1]
        assert a["offered"] == b["offered"] and a["control_rx"] == b["control_rx"]
        assert a["delivered"] > b["delivered"]
        assert a["attempts"]*b["delivered"] < b["attempts"]*a["delivered"]
    out = {s: pooled(rows) for s, rows in runs.items()}
    out["local_closed"] = sum(map(closed, runs["local"]))
    out["local_last_data"] = max(a["last_data_t"] for a in runs["local"])
    if r == 1/8:
        assert out["local_closed"] == 12 and out["local_last_data"] == 381
    return out


def lost():
    f = tape(5, 1, arrivals=[1, 0, 0, 0, 1], p=(1, 1, 0, 1),
             controls=[(0, 1)]+[(1, 1)]*4)
    a = simulate(f, "tree", W=1, gain=10, mode="fixed", R=2, delay=2,
                 calendar=[(1, 0), (0, 0), (1, 0), (0, 0), (0, 0)], trace=True)
    rows = a["trace"]
    assert a["control_lost"] == [1, 0] and a["control_rx"] == [1, 0]
    assert a["cap"] == [0, 1, 0] and a["attempts"] == 7 and a["delay_hist"] == {"1": 1}
    assert [z["reports"][0] for z in rows] == [10, 10, 10, 10, 50]
    assert rows[4]["incoming"] == [["A", 2, 50]] and rows[4]["end_parent"] == "B"
    return dict(beacons=[z["beacons"] for z in rows], data=[z["data"] for z in rows],
                reports=[z["reports"] for z in rows], attempts=a["attempts"], drops=a["cap"])


if __name__ == "__main__":
    print(json.dumps(dict(legacy=legacy(), retained=retained(), tree_win=paired(1/8, "tree"),
                          queue_win=paired(1, "local"), lost=lost()), sort_keys=True, allow_nan=False))

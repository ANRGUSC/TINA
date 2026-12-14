"""Tiny exact checks for paid changes, unit buffers and three-slot masks.

A is bit 0. Histories use queue occupancy immediately before each offer.
There are no imports from any solver. Run with ordinary Python 3.
"""
from fractions import Fraction as F
from itertools import product
import json

W = (1, 5, 5, 5, 5, 5, 5, 1)
MASKS, LANES = range(8), range(3)
FIELDS = ("setup", "reject", "failed", "recovery", "delivered", "attempts")


def play(masks, commands=None, *, repair=False, flush=False):
    """Replay packet IDs. A tuple of commands holds one route per epoch.

    Without commands use the queue rule (possibly repaired). Passing flush
    deliberately applies the wrong model, for the boundary contrast only.
    """
    installed, slots = 0, 3 * len(masks)
    q, served, lost = {}, set(), set()
    seen, actions, epochs = [], [], []
    setup = reject = failed = recovery = attempts = 0
    for t in range(slots):
        e, k = divmod(t, 3)
        seen.append(sum(1 << i for i in q))
        if commands is not None:
            lane = commands[e]
        elif repair and seen == [0, 1, 1, 3]:
            lane = 1
        else:
            lane = min(LANES, key=lambda i: (i in q, i != installed, i))
        actions.append("ABC"[lane])
        if installed != lane:
            installed = lane
            setup += 1
            lost.add(t)
        else:
            attempts += 1
            if lane in q:
                reject += 1
                lost.add(t)
            else:
                q[lane] = t
        for i in tuple(q):
            attempts += 1
            if masks[e] & (1 << i):
                served.add(q.pop(i))
            else:
                failed += 1
        if k == 2:
            epochs.append([setup, reject, failed, sum(1 << i for i in q)])
            if flush or t == slots - 1:
                recovery += len(q)
                attempts += len(q)
                served.update(q.values())
                q.clear()
    assert served.isdisjoint(lost) and served | lost == set(range(slots))
    assert len(served) + setup + reject == slots
    assert attempts == 2 * len(served) + reject + failed
    ledger = setup, reject, failed, recovery, len(served), attempts
    return ledger, seen, "".join(actions), epochs


def mean(rows):
    mass = sum(w for w, _ in rows)
    total = [sum(w * row[i] for w, row in rows) for i in range(len(FIELDS))]
    s, r, _, _, y, t = total
    values = {key: str(F(v, mass)) for key, v in zip(FIELDS, total)}
    return dict(values, drops=str(F(s + r, mass)), pooled=str(F(t, y)))


def controls():
    # At p=0 only A's first traffic bit can inform the second command.
    worlds = list(product(MASKS, repeat=2))

    def evaluate(rule):
        return mean([(W[x] * W[y], play((x, y), rule(x & 1))[0])
                     for x, y in worlds])

    maps = [evaluate(lambda bit, a=a: (a[0], a[1 + bit]))
            for a in product(LANES, repeat=3)]
    loss = min(maps, key=lambda r: (F(r["drops"]), F(r["attempts"])))
    ratio = min(maps, key=lambda r: (F(r["pooled"]), F(r["drops"])))
    greedy = evaluate(lambda bit: None)
    assert (loss["drops"], loss["pooled"]) == ("9/4", "17/5")
    assert (ratio["drops"], ratio["pooled"]) == ("3", "13/4")
    assert (greedy["drops"], greedy["pooled"]) == ("19/16", "887/308")
    return dict(held_maps=len(maps), held_loss=loss, held_ratio=ratio, g=greedy)


def carry():
    out = {}
    for i in LANES:
        for flush in (False, True):
            row, obs, acts, ends = play((0, 0, 0), (0, 1, i), flush=flush)
            out[acts[::3] + ("_flush" if flush else "")] = dict(
                ledger=row, queues=obs, cumulative_SRF_and_mask=ends)
    assert out["ABA"]["ledger"] == (2, 5, 14, 2, 2, 23)
    assert out["ABC"]["ledger"] == (2, 4, 16, 3, 3, 26)
    assert out["ABA_flush"]["ledger"] == (2, 4, 7, 3, 3, 17)
    assert out["ABC_flush"]["ledger"] == out["ABA_flush"]["ledger"]
    return out


def hidden():
    # At the last review only A0, B0, A1 have arrived from traffic epochs.
    # Fix all three to 1. Older, independent pre-traffic reports can be fixed.
    totals, mass = [0, 0, 0], 0
    for x, y, z in product(MASKS, repeat=3):
        if x & 3 != 3 or y & 1 != 1:
            continue
        weight = W[x] * W[y] * W[z]
        mass += weight
        for lane in LANES:
            row, _, _, ends = play((x, y, z), (2, 1, lane))
            totals[lane] += weight * (sum(row[:2]) - sum(ends[1][:2]))
    values = [str(F(total, mass)) for total in totals]
    assert mass == 6 * 16 * 32 and values == ["3/2", "13/8", "169/96"]
    pair = [play((x, 1, 0), (2, 1, 2)) for x in (3, 7)]
    assert [t[1][6] for t in pair] == [6, 2]
    assert [t[0] for t in pair] == [(3, 4, 13, 2, 2, 21), (3, 2, 7, 2, 4, 17)]
    return dict(last_drops_ABC=values, CBC_ledgers=[t[0] for t in pair])


def frozen():
    out = {}
    for e in (2, 3, 4):
        remote, local = [], []
        for m in MASKS:
            rows = [play((m,) * e, cmd)[0] for cmd in product(LANES, repeat=e)]
            remote.append((W[m], min(rows, key=lambda r: (-r[4], r[5]))))
            local.append((W[m], play((m,) * e)[0]))
        r, q = mean(remote), mean(local)
        assert F(r["drops"]) == F(15 + 3*e - min(e, 3), 32)
        assert F(q["drops"]) == F(3*e + 17, 32)
        out[e] = dict(held=r, g=q)
    return out


def repair():
    # Average conditional on the two copy/redraw coins. Redraw allows repeats.
    rows = {pair: [[], []] for pair in ("RR", "RC", "CR", "CC")}
    table, conditional = {}, [0, 0]
    for x, y, z in product(MASKS, repeat=3):
        traces = [play((x, y, z), repair=fix) for fix in (False, True)]
        assert (traces[0][1][:4] == [0, 1, 1, 3]) == (x in (0, 4))
        for flags, by_rule in rows.items():
            w = W[x]
            for flag, a, b in zip(flags, (x, y), (y, z)):
                w *= 32 * (a == b) if flag == "C" else W[b]
            for saved, trace in zip(by_rule, traces):
                saved.append((w, trace[0]))
        if x in (0, 4):
            middle = [[acts[3:6], sum(end[1][:2]) - 1, obs[6]]
                      for _, obs, acts, end in traces]
            old = table.setdefault(y, middle)
            assert old == middle
            for n, (row, _, _, _) in enumerate(traces):
                conditional[n] += W[x] * W[y] * W[z] * (sum(row[:2]) - 1)
    remaining = [str(F(v, 6 * 32**2)) for v in conditional]
    assert remaining == ["131/64", "1043/512"]
    totals = {}
    for flags, pair in rows.items():
        assert all(sum(w for w, _ in saved) == 32**3 for saved in pair)
        g, h = (F(mean(saved)["drops"]) for saved in pair)
        totals[flags] = [str(g), str(h), str(g - h)]
    assert totals == {"RR": ["14759/8192", "1843/1024", "15/8192"],
                      "RC": ["43/32", "43/32", "0"],
                      "CR": ["643/512", "723/512", "-5/32"],
                      "CC": ["13/16", "31/32", "-5/32"]}
    return dict(drops_g_h_gain=totals, middle_commands_drops_queues_g_h=table,
                conditional_iid_remaining=remaining)


if __name__ == "__main__":
    print(json.dumps(dict(weights=W, ledger_fields=FIELDS, iid_two=controls(),
                          carry=carry(), hidden=hidden(), frozen=frozen(), repair=repair()),
                     indent=2, sort_keys=True))

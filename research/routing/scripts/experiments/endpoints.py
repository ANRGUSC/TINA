#!/usr/bin/env python3
"""Independent work accounting for the fixed window and a hypothetical flush."""
from fractions import Fraction
import json
from pathlib import Path


def readout(x):
    """All packets left at the source still owe two successful data hops."""
    y, t = x["delivered"], x["attempts"]
    qs, qr = x["end_S"], x["end_A"] + x["end_B"]
    f = t - sum(x["ack_" + link] for link in ("SA", "SB", "AD", "BD"))
    wasted = x["drop_A"] + x["drop_B"]
    assert f >= 0
    assert t == 2*y + f + wasted + qr
    assert x["generated"] == y + x["tail_drops"] + qs + qr
    after = Fraction(t + 2*qs + qr, y + qs + qr)
    assert after == 2 + Fraction(f + wasted, y + qs + qr)
    return Fraction(t, y), after


def main():
    data = json.loads(Path(__file__).with_name("network-results.json").read_text())
    rows = 0
    by_key = {}
    flips, orders = [], []
    for case in data["cases"]:
        p, b = case["profile"], case["block"]
        for rule, values in case["pooled"].items():
            assert values["generated"] == 70041
            readout(values)
            by_key[p, b, rule] = values
            for raw in case["runs"][rule]:
                run = dict(zip(data["run_columns"], raw, strict=True))
                run.update(attempts=sum(run["tx_" + e] for e in ("SA", "SB", "AD", "BD")),
                           tail_drops=sum(run["drop_" + i] for i in ("S", "A", "B")))
                readout(run)
                rows += 1
        for pair in case["paired"]:
            left, right = pair.split(" vs ")
            l, r = case["pooled"][left], case["pooled"][right]
            t, tf = readout(l)
            s, sf = readout(r)
            if (t - s) * (tf - sf) < 0:
                flips.append([p, b, pair, *[round(float(v), 6) for v in (t, s, tf, sf)]])
            if (l["tail_drops"] - r["tail_drops"]) * (l["delivered"] - r["delivered"]) > 0:
                orders.append([p, b, pair])
    assert rows == 1728 and len(by_key) == 144
    assert any(z[:3] == ["complementary", 1, "BCP@0 vs CTPbit@0"] for z in flips)
    assert ["common", 64, "BCP@0 vs CTP0@0"] in orders
    # Data attempts in the two fast-switching examples, separated by cause.
    summary = {}
    for p in ("complementary", "strong_A"):
        for rule in ("BCP@0", "CTP@0"):
            v = by_key[p, 1, rule]
            failures = v["attempts"] - sum(v["ack_" + e] for e in ("SA", "SB", "AD", "BD"))
            summary[f"{p} {rule}"] = dict(failed=failures,
                rejected_after_ack=v["drop_A"] + v["drop_B"],
                relay_resident=v["end_A"] + v["end_B"], delivered=v["delivered"])
    print(json.dumps(dict(runs=rows, pooled=len(by_key), sign_changes=flips,
                          drop_and_delivery_disagreements=orders, breakdown=summary),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()

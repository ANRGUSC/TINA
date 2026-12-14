#!/usr/bin/env python3
"""Exact two-port review decisions with an additive route-change charge."""
import argparse
import json
from fractions import Fraction as F


def benefit(rho, age, length):
    if rho == 1:
        return F(length)
    return rho**age * (1 - rho**length) / (1 - rho)


def latest(t, clock):
    period, phase, up, down = clock
    limit = t - up - down
    if limit < phase:
        return None
    return limit - (limit - phase) % period


def plan(flip, fee, holds, ages=None, start=12, clocks=()):
    flip, fee = F(flip), F(fee)
    if not 0 <= flip <= F(1, 2) or fee < 0:
        raise ValueError("require 0 <= flip <= 1/2 and fee >= 0")
    if start < 0 or not holds or min(holds) <= 0:
        raise ValueError("require a nonnegative start and positive hold lengths")
    if clocks and ages is not None:
        raise ValueError("supply ages or clocks separately")
    for clock in clocks:
        if len(clock) != 4 or not 0 <= clock[1] < clock[0] or min(clock[2:]) < 0:
            raise ValueError("clock needs period,phase,up,down with 0 <= phase < period and nonnegative delays")
    if not clocks:
        ages = [2] if ages is None else ages
        if len(ages) == 1:
            ages = ages * len(holds)
        if len(ages) != len(holds) or min(ages) < 0:
            raise ValueError("supply one nonnegative age or one age per hold")

    rows, t = [], start
    for i, length in enumerate(holds):
        row = dict(time=t, hold=length)
        if clocks:
            stamps = [latest(t, clock) for clock in clocks]
            row["clock_timestamps"] = stamps
            stamp = max((z for z in stamps if z is not None), default=None)
        else:
            stamp = t - ages[i]
        if stamp is None or stamp < 0:
            raise ValueError(f"no usable sample at time {t}. Increase --start")
        if rows and stamp < rows[-1]["timestamp"]:
            raise ValueError(f"timestamps must be nondecreasing at time {t}")
        row.update(timestamp=stamp, age=t-stamp)
        rows.append(row)
        t += length

    rho = 1 - 2*flip
    aligned, gap, next_stamp = F(0), F(0), None
    for row in reversed(rows):
        z, d, length = row["timestamp"], row["age"], row["hold"]
        a = rho**(next_stamp-z) if next_stamp is not None else F(1)
        b = benefit(rho, d, length)
        advantage = b + a*gap
        aligned += (length-b)/2 + (1-a)*gap/2
        gap = min(fee, advantage)
        action = "tie" if fee == advantage else "switch" if fee < advantage else "stay"
        row.update(error_now=(1-rho**d)/2, hold_benefit=b, advantage=advantage,
                   aligned_action="tie" if fee == advantage == 0 else "stay",
                   opposed_action=action, aligned_cost=aligned, opposed_cost=aligned+gap,
                   opposed_if_switch=aligned+fee, opposed_if_stay=aligned+advantage)
        next_stamp = z

    # First-review price boundary from all prefixes, varying the fee at every date.
    limit = benefit(rho, rows[0]["age"], sum(holds))
    for row in rows[1:]:
        factor = 1 - rho**(row["timestamp"]-rows[0]["timestamp"])
        if factor:
            limit = min(limit, benefit(rho, rows[0]["age"], row["time"]-start)/factor)
    return dict(model="Two complementary ports, exogenous reports of one sign, additive fee, no queue or outage",
                flip=flip, fee=fee, persistence=rho, clocks=clocks,
                first_break_even_fee=limit, reviews=rows)


def self_check():
    # flip, fee, holds, ages, first advantage, first decision, optimal opposed cost
    tests = [
        ("fast", "1/4", "1", [5], [2], "31/64", "stay", "351/128"),
        ("tie", "1/4", "31/64", [5], [2], "31/64", "tie", "351/128"),
        ("slow", "1/10", "1", [5], [2], "33616/15625", "switch", "2.424288"),
        ("one_slot", "1/10", "1", [1], [2], "16/25", "stay", "41/50"),
        ("five_reviews", "1/10", "1", [1]*5, [2], "36/25", "switch", "2.264"),
        ("fixed_age", "1/4", "7/20", [1, 1], [2], "3/8", "switch", "93/80"),
        ("fresher", "1/4", "7/20", [1, 1], [2, 1], "27/80", "stay", "35/32"),
        ("frozen", "0", "5", [2, 3], [2], "5", "tie", "5"),
        ("fair", "1/2", "0", [2], [1], "0", "tie", "1"),
    ]
    results = {}
    for name, p, c, holds, ages, gain, policy, cost in tests:
        result = plan(F(p), F(c), holds, ages)
        first = result["reviews"][0]
        actual = first["advantage"], first["opposed_action"], first["opposed_cost"]
        if actual != (F(gain), policy, F(cost)):
            raise AssertionError((name, actual))
        if (F(c) <= result["first_break_even_fee"]) != (policy != "stay"):
            raise AssertionError(name)
        results[name] = dict(advantage=actual[0], opposed_action=policy, opposed_cost=actual[2])
    timed = plan(F("1/4"), F("7/20"), [1, 1], clocks=[(2, 0, 0, 1)])
    if timed["first_break_even_fee"] != F(1, 3) or any(
            x["timestamp"] != z for x, z in zip(timed["reviews"], [10, 12])):
        raise AssertionError("periodic clock")
    return dict(checks=results, clock_break_even=timed["first_break_even_fee"], status="passed")


def integers(text):
    return [int(item) for item in text.split(",")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--flip", default="1/10", help="per-slot flip probability, default 1/10")
    parser.add_argument("--fee", default="1", help="missed services per change, default 1")
    parser.add_argument("--holds", type=integers, default=[1]*5, help="slot counts, default 1,1,1,1,1")
    parser.add_argument("--start", type=int, default=12, help="first review slot, default 12")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--ages", type=integers, help="one age or a list, default 2")
    source.add_argument("--clock", action="append", type=integers, metavar="PERIOD,PHASE,UP,DOWN",
                        help="repeat for reporters of the same sign")
    parser.add_argument("--self-check", action="store_true", help="replay the exact examples and exit")
    args = parser.parse_args()
    try:
        output = self_check() if args.self_check else plan(
            args.flip, args.fee, args.holds, args.ages, args.start, args.clock or [])
        print(json.dumps(output, indent=2, sort_keys=True, default=str))
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()

"""Exact finite tests for tree-lag.md. Python 3.10+, standard library only.

Branch on observed radio outcomes and call the packet simulator on every
history. Counterfactual outcomes on unattempted links are arbitrary fillers.
"""
from fractions import Fraction as Q
from itertools import product
import json
from tree_sim import Frame, simulate

d, z = Q(4, 5), Q(1, 4)
m, eps, w = Q(3, 4), Q(1, 16), Q(1, 2)
low = (d-z)/(1-d*z)
high = (d+z)/(1+d*z)


def direct_report(a):
    return Q(1, 2) + d*z**a/4


def genie():
    """Give both old signs before the last attempted frame, try either action."""
    count = 0
    grid = [Q(i, 10) for i in range(1, 10)]
    for u, v in [*product(grid, repeat=2), (d, z), (Q(3, 5), Q(1, 3))]:
        best = 0
        for a, b in product((-v, v), repeat=2):
            values = []
            for x, other in ((a, b), (b, a)):
                cell = 0
                for y in (-1, 1):
                    chance = (1+u*y*x)/2
                    updated = (x+u*y)/(1+u*y*x)
                    gap = y*(updated-other)
                    assert (u-v)/(1-u*v)-v <= gap <= (u+v)/(1+u*v)+v
                    if u*(1+v*v) >= 2*v:
                        assert gap >= 0
                    elif a != b:
                        assert (updated-other)*(x-other) > 0
                    cell += chance * (1+u*v*max(updated, other))/2
                values.append(cell)
            assert values[0] == values[1]
            best += max(values)/4
        assert best == Q(1, 2)+u*v*max(u, v+u*(1-v*v)/2)/4
        assert Q(1, 2)+u*v*v/4 < best < Q(1, 2)+u*v/4
        count += 1
    return dict(cases=count, ack=Q(1, 2)+z*d*d/4,
                age_one=direct_report(1), age_two=direct_report(2),
                min_loss=z*d*(low-z)/2, max_loss=z*d*(high+z)/2)


def update(x, y, center, radius):
    """Posterior mean of a fair hidden sign, given one Bernoulli observation."""
    c, a = (center, radius) if y else (1-center, -radius)
    prob = c+a*x
    return prob, (a+c*x)/prob


def check_tree(direct, W, mode, gain, margin):
    """Exact expectation. Simulator sees selected ACKs and delivered controls only."""
    n = 7 if direct else 5
    data = list(range(n)) if direct else [0, 1, 3, 4]
    buckets = [(0, 1) if direct else (0, 1, 2)]*len(data)
    signals = [(0, 0)] if direct else list(product((0, 1), repeat=2))
    mass = score = disagree = penalty = bias = paths = 0
    base = Q(len(data), 2)+sum((z**(b-a)*d*d/4 for a, b in zip(data, data[1:])), Q())
    for outcomes, control in product(product(*buckets), signals):
        script = dict(zip(data, outcomes))
        tape = []
        for t in range(n):
            u = script.get(t, 0)
            tape.append(Frame(int(t in script), (int(u>0),)*2 + (int(u==2),)*2,
                              control, (0,)*4))
        run = simulate(tape, direct=direct, W=W, mode=mode, gain=gain, margin=margin,
                       R=30 if direct else 1, K=1, lo=3, hi=3, reset=0, jitter=False,
                       B=1, trace=True)
        assert run["control_attempts"] == (0 if direct else 2)
        belief = [Q(0)]*4
        chance = Q(1, len(signals))
        previous = None
        weighted = actual_loss = exit_bias = 0
        for row in run["trace"]:
            t = row["t"]
            if t in script:
                edge, _, _, ok = row["data"][0]
                i = ("SA", "SB").index(edge)
                p = (1+d*belief[i])/2
                if previous is not None:
                    j, y, s = previous
                    if (i==j) != bool(y):
                        weighted += z**(t-s)
                        difference = d*(belief[1-i]-belief[i])/2
                        assert low-z <= difference*2/(d*z**(t-s)) <= high+z
                        actual_loss += difference
                previous = i, ok, t
                prob, belief[i] = update(belief[i], ok, Q(1, 2), d/2)
                chance *= prob
                if not direct:
                    exit_bias += p*eps*belief[2+i]
                    if ok:
                        prob, belief[2+i] = update(belief[2+i], row["data"][1][3], m, eps)
                        chance *= prob
            else:
                assert not row["data"] and len(row["beacons"]) == 2
            belief = [x*rate for x, rate in zip(belief, (z, z, w, w))]
        mass += chance
        score += chance*run["delivered"]
        disagree += chance*weighted
        penalty += chance*actual_loss
        bias += chance*exit_bias
        paths += 1
    assert mass == 1
    factor = 1 if direct else m
    assert score == factor*(base-penalty)+bias
    delta = 0 if direct else eps*w**2*len(data)
    assert abs(bias) <= delta
    lo = factor*(base-disagree*d*(high+z)/2)-delta
    hi = factor*(base-disagree*d*(low-z)/2)+delta
    assert lo <= score <= hi
    return dict(direct=direct, W=W, gain=gain, mode=mode, margin=margin, paths=paths,
                score=score/n, lower=lo/n, upper=hi/n, weighted_errors=disagree,
                exit_bias=bias/n)


def traps():
    """Simulator witnesses of the two structural failures, not sample averages."""
    for theta, first, suffix in product((0, 15), range(5), product((0, 1), repeat=5)):
        script = (1,)*first + (0,) + suffix
        run = simulate([Frame(1, (ok, ok, 0, 0), (0, 0), (0,)*4) for ok in script],
                       W=1, gain=10, margin=theta, mode="legacy", direct=True, tie=1)
        assert run["tx"][:2] == [len(suffix), first+1] and run["changes"] == 1
    count = forced = 0
    for theta, tie, prefix in product((0, 15), (0, 1), product(range(3), repeat=3)):
        codes = (*prefix[:2], 0, prefix[2], 1, 0, 0, 0)
        frames = [Frame(int(t%3 != 2), (int(u>0),)*2+(int(u==2),)*2, (1, 1), (0,)*4)
                  for t, u in enumerate(codes)]
        run = simulate(frames, K=1, R=1, W=1, gain=10, margin=theta, mode="legacy",
                       tie=tie, B=1, lo=3, hi=3, jitter=False, reset=0, trace=True)
        arms = [run["trace"][t]["data"][0][0] for t in (3, 4, 6, 7)]
        assert "SA" in arms and run["control_attempts"] == 4
        count += 1
        forced += int(arms[:3] == ["SB"]*3)
    assert forced > 0
    event = (Q(1, 4)*Q(2, 3))**2 * Q(2, 3)*Q(1, 5)*Q(1, 4)
    gap = Q(2, 3)*Q(7, 10)-Q(1, 3)*Q(4, 5)
    assert gap > 0
    return dict(direct=320, diamond=count, fourth_forced=forced, event_floor=event,
                shortfall_per_frame=event*gap/6)


def checks():
    rows = [check_tree(direct, W, mode, gain, theta)
            for direct in (True, False)
            for W, mode, gain in ((1, "legacy", 10), (1, "retain", 10),
                                  (2, "retain", 10), (5, "retain", 1))
            for theta in (0, 15)]
    return dict(status="pass", genie=genie(), traps=traps(), trees=rows,
                histories=sum(row["paths"] for row in rows))


if __name__ == "__main__":
    print(json.dumps(checks(), default=str, sort_keys=True, allow_nan=False))

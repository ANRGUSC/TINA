#!/usr/bin/env python3
"""Exact affordable delivery rates under a frozen exchangeable mask.

--counts gives total weights on 0,...,K live lanes, uniform within a count.
Each point is (expected deliveries, expected attempts, attaining schedule).
The schedule for a queue policy lists the remaining slot counts at new
tests after failures. For held policies it is the number of distinct lanes
on the all-dead mask. The held list omits dominated nonempty-mask behavior.
"""
import argparse
import json
from fractions import Fraction as F
from itertools import product
from math import comb


def blocked(counts):
    """u[i] is the probability the first i distinct lanes all fail."""
    n = len(counts) - 1
    if n < 1 or min(counts) < 0 or sum(counts) <= 0:
        raise ValueError("Supply nonnegative live-count weights with positive sum.")
    return [sum(F(counts[j] * comb(n-i, j), sum(counts) * comb(n, j))
                for j in range(n-i+1)) for i in range(n+1)]


def lower(points):
    """Discard duplicate abscissas, concave vertices and collinear interiors."""
    keep = []
    for row in sorted(points, key=lambda z: z[:2]):
        y, t = row[:2]
        if keep and y == keep[-1][0]:
            continue
        while len(keep) > 1:
            a, b = keep[-2:]
            if (b[1]-a[1])*(y-b[0]) < (t-b[1])*(b[0]-a[0]):
                break
            keep.pop()
        keep.append(row)
    return keep


def schedules(n, H):
    yield (), 0
    for k in range(1, min(n, (H+1)//2)+1):
        S = H-2*k+1
        if n == k == 2:
            # An odd gap forces one rejected stay after a failure.
            for parity in range(min(S, 1)+1):
                for r in sorted({parity, S-(S-parity) % 2}):
                    for b in sorted({0, S-r}):
                        yield (3+r+b, 1+b), parity
        else:
            for j in range(k+1):
                yield tuple(1+2*(k-i)+S*(i <= j) for i in range(1, k+1)), 0


def queue(u, H):
    n = len(u)-1
    if n == 1:
        y = H*(1-u[1])+u[1]
        return [(y, 2*y+(2*H-1)*u[1], (H,))]
    candidates = []
    for h, extra in schedules(n, H):
        y, waste = F(0), extra*u[1]
        for i, slots in enumerate(h, 1):
            y += (u[i-1]-u[i])*slots + u[i]
            waste += u[i]*slots
        candidates.append((y, 2*y+waste, h))
    return lower(candidates)


def held(u, E, L):
    n, H = len(u)-1, E*L
    if n == 1:
        return [(y, t, 1) for y, t, _ in queue(u, H)]
    live = H*(1-u[1])+(H-1)*(u[1]-u[n])
    return lower((live+k*u[n], 2*live+u[n]*(2*H+L*comb(k, 2)-k), k)
                 for k in range(1, min(n, E)+1))


def limiting(u):
    n = len(u)-1
    if n == 1:
        return [(1-u[1], F(2), 1)]
    return lower((1-u[j], 2*(1-u[j])+sum(u[1:j+1], F(0)), j)
                 for j in range(n+1))


def best(curve, need):
    """Return None for an infeasible demand and two vertex indices otherwise."""
    options = []
    for k, (y, t, _) in enumerate(curve):
        if y >= need and y:
            options.append((t/y, y, t, k, k, F(0)))
        if k and curve[k-1][0] < need < y:
            a, b = curve[k-1][:2]
            mix = (need-a)/(y-a)
            cost = b+mix*(t-b)
            options.append((cost/need, need, cost, k-1, k, mix))
    if not options:
        return None
    ans = min(options, key=lambda z: (z[0], -z[1]))
    return dict(zip(("ratio", "Y", "T", "left", "right", "right_probability"), ans))


def check():
    # Direct replay of every action sequence along the all-failure history.
    # After a live test, use that lane to the end. Count both hops explicitly.
    cases = 0
    for n, L, E in ((2, 2, 3), (2, 3, 3), (3, 3, 2), (4, 2, 3)):
        H = L*E
        rows = []
        for cmds in product(range(n), repeat=H):
            row = [[0, 0] for _ in range(n+1)]
            for mask in range(1 << n):
                i, occupied, y, t, stop = 0, set(), 0, 0, False
                for j in cmds:
                    if stop:
                        j = i
                    if i == j:
                        occupied.add(j)
                        t += 1
                    i = j
                    t += len(occupied)
                    good = {a for a in occupied if mask >> a & 1}
                    stop = stop or bool(good)
                    y += len(good)
                    occupied -= good
                col = row[mask.bit_count()]
                col[0] += y+len(occupied)
                col[1] += t+len(occupied)
            rows.append(row)
        for counts in ([1]*(n+1), [1]+[0]*n, [0, 1]+[0]*(n-1),
                       [1]+[5*comb(n, j) for j in range(1, n)]+[1]):
            u = blocked(counts)
            weights = [F(w, comb(n, j)*sum(counts)) for j, w in enumerate(counts)]
            replay = lower(tuple(sum(w*col[d] for w, col in zip(weights, row))
                                 for d in (0, 1)) for row in rows)
            assert replay == [(y, t) for y, t, _ in queue(u, H)]
            cases += 1
        dead = {}
        for cmds in product(range(n), repeat=E):
            i, occupied, t = 0, set(), 0
            for action in cmds:
                for _ in range(L):
                    if i == action:
                        occupied.add(action)
                        t += 1
                    i = action
                    t += len(occupied)
            k = len(occupied)
            dead[k] = min(dead.get(k, t+k), t+k)
        assert dead == {k: 2*H+L*comb(k, 2)-k for k in range(1, min(n, E)+1)}
    u = blocked([1, 15, 15, 1])
    for E in range(2, 41):
        H = 3*E
        assert [(y, t) for y, t, _ in queue(u, H)] == [
            (0, 0), (1, F(5, 2)), (F(31*H-17, 32), F(85*H-50, 32))]
        assert best(held(u, E, 3), F(H, 2))["ratio"] == F(64*H-29, 31*H-13)
    return {"queue_replays": cases, "held_dead_replays": 4, "formula_horizons": 39}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--epochs", type=int, default=3)
    ap.add_argument("--hold", type=int, default=3)
    ap.add_argument("--counts", default="1,15,15,1")
    ap.add_argument("--floor", type=F, action="append")
    args = ap.parse_args()
    if args.epochs < 1 or args.hold < 2:
        ap.error("At least one epoch of two or more slots is required.")
    floors = args.floor or [F(1, 2), F(3, 4), F(9, 10)]
    if not all(0 < x <= 1 for x in floors):
        ap.error("Floors must lie in (0,1].")
    u = blocked([F(x) for x in args.counts.split(",")])
    H = args.epochs*args.hold
    out = {"H": H, "blocked": u, "checks": check(), "queue_limit": limiting(u)}
    for key, curve in (("queue", queue(u, H)), ("held", held(u, args.epochs, args.hold))):
        out[key] = {"vertices": curve,
                    "floors": {str(rho): best(curve, rho*H) for rho in floors}}
    print(json.dumps(out, sort_keys=True, indent=2, default=str))


if __name__ == "__main__":
    main()

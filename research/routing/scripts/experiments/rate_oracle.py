#!/usr/bin/env python3
"""Short exact hulls for the three-relay model. Run from any directory.

The default verifies epochs 1 through 3 for c = 0, 1/8 and 1. Pass
--epochs 2 --copy 1/2 --plans to include executable deterministic trees.
No routing project module or optimizer is imported.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product, groupby
from math import gcd
import json

MASK = range(8)
ROUTE = (1, 2, 4)
W = (1, 5, 5, 5, 5, 5, 5, 1)


def kernel(p):
    a, b = p.numerator, p.denominator
    return 32*b, [[(a*32 if m == n else 0) + (b-a)*W[n]
                   for n in MASK] for m in MASK]


def lower(points):
    h = []
    for v in sorted(points, key=lambda pt: pt[:2]):
        y, t = v[:2]
        if h and h[-1][0] == y:
            continue
        while len(h) >= 2:
            a, b = h[-2:]
            if (b[1]-a[1])*(y-b[0]) < (t-b[1])*(b[0]-a[0]):
                break
            h.pop()
        h.append(v)
    return h


def branches(d):
    # Minkowski sum. Merge edges by slope to avoid a Cartesian product.
    picks, events = {}, []
    y = t = 0
    for obs, h in d.items():
        picks[obs] = h[0][2]
        y += h[0][0]
        t += h[0][1]
        for a, b in zip(h, h[1:]):
            dy, dt = b[0]-a[0], b[1]-a[1]
            events.append((F(dt, dy), dy, dt, obs, b[2]))
    h = [(y, t, tuple(picks.items()))]
    slope = lambda e: e[0]
    for _, edges in groupby(sorted(events, key=slope), key=slope):
        for _, dy, dt, obs, w in edges:
            y += dy
            t += dt
            picks[obs] = w
        h.append((y, t, tuple(picks.items())))
    return h


def queue(E, p, installed=1, belief=W, forced=None):
    """All slot-by-slot histories, with exact integer Bayesian filtering."""
    D, K = kernel(p)
    H = 3*E

    @cache
    def solve(s, i, q, mass):
        options = []
        rest = D**(E-1-s//3)
        choices = (forced,) if forced and s == 0 else ROUTE
        for j in choices:
            first = int(i == j)
            tests = q | (j if first else 0)
            y = 0
            t = sum(mass)*(first + tests.bit_count())
            obs = {}
            for m, w in enumerate(mass):
                if w:
                    nxt = tests & ~m
                    y += w*(tests & m).bit_count()
                    if s+1 == H:
                        y += w*nxt.bit_count()
                        t += w*nxt.bit_count()
                    else:
                        obs.setdefault(nxt, [0]*8)[m] += w
            children = {}
            for nxt, row in obs.items():
                if (s+1) % 3 == 0:
                    row = [sum(K[m][n]*row[m] for m in MASK) for n in MASK]
                g = gcd(*row)
                subtree = solve(s+1, j, nxt, tuple(w//g for w in row))
                children[nxt] = [(g*Y, g*T, tree) for Y, T, tree in subtree]
            for Y, T, tree in branches(children):
                options.append((y*rest+Y, t*rest+T, (j, tree)))
        return lower(options)
    hull = solve(0, installed, 0, belief)
    solve.cache_clear()
    total = sum(belief)*D**(E-1)
    return [(F(y, total), F(t, total), plan) for y, t, plan in hull]


@cache
def raw(masks, commands):
    """Replay a mask path and held command sequence, including recovery."""
    i = 1
    q = y = t = 0
    for m, j in zip(masks, commands):
        for _ in range(3):
            if i == j:
                t += 1
                q |= j
            i = j
            t += q.bit_count()
            y += (m & q).bit_count()
            q &= ~m
    return y+q.bit_count(), t+q.bit_count()


def transcript(masks):
    # Full initial information and each subsequent triplet of arrivals.
    bits = (masks[0] << 3) | ((masks[1] & 3) << 1) | (masks[2] & 1)
    return (bits,) + tuple((masks[s] & 4) | (masks[s+1] & 2) | (masks[s+2] & 1)
                          for s in range(1, len(masks)-3))


def held(E, p):
    """Full monitor and traffic paths. No queue or sink observations."""
    D, K = kernel(p)
    paths = defaultdict(lambda: defaultdict(int))
    if p == 1:
        words = ((m,)*(E+3) for m in MASK)
    else:
        words = product(MASK, repeat=E+3)
    for z in words:
        w = W[z[0]]
        for m,n in zip(z, z[1:]):
            w *= K[m][n]
        paths[transcript(z)][z[3:]] += w
    prefixes = list(product(ROUTE, repeat=E-1))
    opt = {}
    for reports, row in paths.items():
        result = {}
        for actions in prefixes:
            candidates = []
            for j in ROUTE:
                commands = actions+(j,)
                y = t = 0
                for masks, weight in row.items():
                    Y, T = raw(masks, commands)
                    y += Y*weight
                    t += T*weight
                candidates.append((y,t,(j, ())))
            result[actions] = lower(candidates)
        opt[reports] = result
    for s in reversed(range(1, E)):
        partial = defaultdict(dict)
        for reports, result in opt.items():
            partial[reports[:-1]][reports[-1]] = result
        opt = {}
        for reports, children in partial.items():
            result = {}
            for actions in product(ROUTE, repeat=s-1):
                cand = []
                for j in ROUTE:
                    sums = branches({o: branch[actions+(j,)] for o, branch in children.items()})
                    cand.extend((y, t, (j, plan)) for y, t, plan in sums)
                result[actions] = lower(cand)
            opt[reports] = result
    out = branches({o[0]: v[()] for o, v in opt.items()})
    total = 32*D**(E+2)
    return [(F(y, total), F(t, total), tree) for y, t, tree in out]


def floor(h, demand):
    if h[-1][0] < demand:
        return None
    candidates = [(t/y, y, t, k, k, F(0)) for k, (y, t, _) in enumerate(h)
                  if y >= demand and y]
    for k, (a, b) in enumerate(zip(h, h[1:])):
        if a[0] < demand < b[0]:
            mix = (demand-a[0])/(b[0]-a[0])
            t = (1-mix)*a[1]+mix*b[1]
            candidates.append((t/demand, demand, t, k, k+1, mix))
    return min(candidates, key=lambda x: (x[0],-x[1]))


def dated_test():
    """Same latest dates and outcomes. Different optimal final-epoch actions."""
    p = F(1, 2)
    _, K = kernel(p)
    answer = {}
    for old in (0, 1):
        # Record every observation, including services during setup.
        for m, n in product(MASK, repeat=2):
            if m & 3 != old+2 or not n & 1:
                continue
            i, q, seen, history = 1, 0, {}, []
            for slot, lane in enumerate((1, 2, 2, 1, 1, 2), 1):
                z = m if slot <= 3 else n
                tests = q | (lane if lane == i else 0)
                for a in ROUTE:
                    if a & tests:
                        seen[a] = (slot, bool(z & a))
                i, q = lane, tests & ~z
                history.append(q)
            assert (i, q, seen) == (2, 0, {1: (5, True), 2: (3, True)})
            assert history == [1-old]*3+[0]*3
        post = tuple(sum(W[m]*K[m][n] for m in MASK if m & 3 == old+2)
                     if n & 1 else 0 for n in MASK)
        now = tuple(sum(post[n]*K[n][z] for n in MASK) for z in MASK)

        def b_live(weights):
            return F(sum(weights[z] for z in MASK if z & 2), sum(weights))

        scores = [min(t-3*y for y, t, _ in queue(1, p, 2, now, j)) for j in ROUTE]
        assert scores == [F(-5, 4), (F(-21, 32), F(-143, 96))[old], F(-3, 4)]
        assert b_live(post) == (F(3, 8), F(19, 24))[old]
        assert b_live(now) == (F(7, 16), F(31, 48))[old]
        answer[("down", "up")[old]] = dict(B_before=b_live(post),
                                           B_after=b_live(now), scores=scores)
    return answer


def packet_replay(masks, commands, plan=None):
    """Independent packet-ID simulation. When plan is given, use only queues."""
    installed = 1
    residents = {}
    received = set()
    attempts = admissions = 0
    for s in range(3*len(masks)):
        if plan is None:
            lane = commands[s//3]
        else:
            lane, children = plan
        if installed == lane:
            attempts += 1
            if lane not in residents:
                residents[lane] = s
                admissions += 1
        installed = lane
        for relay, label in list(residents.items()):
            attempts += 1
            if masks[s//3] & relay:
                received.add(label)
                del residents[relay]
        if plan is not None and s+1 < 3*len(masks):
            plan = dict(children)[sum(residents)]
    attempts += len(residents)
    received.update(residents.values())
    assert admissions == len(received)
    return admissions, attempts


def replay(E, p, h, selected, is_held):
    """Check every selected tree on every positive-probability path."""
    n = E+3 if is_held else E
    D, K = kernel(p)
    scale = 32*D**(n-1)
    totals = {k: [0, 0] for k in selected}
    leaves = {}

    def fill(children, prefix, actions, k):
        for label, (route, future) in children:
            if future:
                fill(future, prefix+(label,), actions+(route,), k)
            else:
                leaves.setdefault(prefix+(label,), {})[k] = actions+(route,)

    if is_held:
        for k in selected:
            fill(h[k][2], (), (), k)
    words = ((m,)*n for m in MASK) if p == 1 else product(MASK, repeat=n)
    checked = 0
    tab = {}
    for word in words:
        w = W[word[0]]
        for m, z in zip(word, word[1:]):
            w *= K[m][z]
        if not w:
            continue
        checked += 1
        if is_held:
            observations = [word[0]*8+(word[1] % 4)*2+word[2] % 2]
            for t in range(1, E):
                observations.append(sum(word[t+3-age] & lane
                                        for age, lane in enumerate(ROUTE, 1)))
            for k, commands in leaves[tuple(observations)].items():
                key = (word[3:], commands)
                if key not in tab:
                    tab[key] = packet_replay(*key)
                y, t = tab[key]
                totals[k][0] += y*w
                totals[k][1] += t*w
        else:
            for k in selected:
                y, t = packet_replay(word, None, h[k][2])
                totals[k][0] += y*w
                totals[k][1] += t*w
    for k in selected:
        y, t = totals[k]
        assert (F(y, scale), F(t, scale)) == h[k][:2]
    return {"vertices": selected, "paths_per_vertex": checked}


def case(E, p, floors, plans=False):
    out = {"epochs": E, "copy": p, "c": E*(1-p)}
    H = 3*E
    for fn in (held, queue):
        h = fn(E, p)
        y, t = h[-1][:2]
        results = {}
        selected = {len(h)-1}
        for rho in floors:
            choice = floor(h, rho*H)
            results[str(rho)] = None
            if choice is not None:
                selected.update(choice[3:5])
                results[str(rho)] = dict(zip(("ratio", "Y", "T", "left", "right",
                                              "right_probability"), choice))
        selected = sorted(selected)
        row = {"vertices": [pt[:2] for pt in h], "floors": results,
               "best_at_max_Y": t/y, "replay": replay(E, p, h, selected, fn is held)}
        if plans:
            row["plans"] = {k: h[k][2] for k in selected}
        out[fn.__name__] = row
        if fn is queue:
            assert h[0][:2] == (0, 0) and h[1][:2] == (1, F(5, 2))
        if E == 2 and p == F(1, 2):
            if fn is queue:
                assert [pt[:2] for pt in h] == [
                    (0, 0), (1, F(5, 2)), (F(5, 2), F(107, 16)),
                    (F(5135, 1024), F(14297, 1024)),
                    (F(5165, 1024), F(14417, 1024)), (F(323, 64), F(14453, 1024))]
                assert floor(h, F(3))[0] == F(335117, 123600)
                assert floor(h, F(4))[0] == F(454301, 164800)
            else:
                assert (y, t) == (F(17644635, 4194304), F(96724625, 8388608))
                assert floor(h, F(3))[:3] == floor(h, F(4))[:3] == (
                    F(1506145, 550902), F(275451, 65536), F(1506145, 131072))
        if p == 1 and E >= 2:
            if fn is queue:
                assert (y, t) == (F(31*H-17, 32), F(85*H-50, 32))
            else:
                assert floor(h, F(H, 2))[0] == F(64*H-29, 31*H-13)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--epochs", type=int, choices=(1, 2, 3))
    ap.add_argument("--copy", type=F)
    ap.add_argument("--floor", type=F, action="append")
    ap.add_argument("--plans", action="store_true")
    args = ap.parse_args()
    if args.copy is not None and not (0 <= args.copy <= 1):
        ap.error("Copy probability must lie in [0,1].")
    if args.floor and any(not 0 < rho <= 1 for rho in args.floor):
        ap.error("A fractional floor must lie in (0,1].")
    report = {"last_test_collision": dated_test(), "cases": []}
    for E in ([args.epochs] if args.epochs else (1, 2, 3)):
        probabilities = ([args.copy] if args.copy is not None else
                         [1-c/E for c in (F(0), F(1, 8), F(1))])
        for p in probabilities:
            floors = args.floor or [F(1, 2), F(2, 3), F(3, 4), F(9, 10)]
            row = case(E, p, floors, args.plans)
            if E == 2 and p == F(1, 2):
                vertices = row["queue"]["vertices"]
                a, b = vertices[2:4]
                beta = (b[1]-a[1])/(b[0]-a[0])
                opt = min(t/y for y, t in row["held"]["vertices"])
                cross = (beta*a[0]-a[1])/(beta-opt)/(3*E)
                assert F(1, 2) < cross == F(2059914395, 3605529968) < F(2, 3)
                assert row["held"]["best_at_max_Y"] < F(454301, 164800)
                row["crossing_floor"] = cross
            report["cases"].append(row)
    print(json.dumps(report, default=str, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

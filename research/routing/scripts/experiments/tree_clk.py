"""Finite checks for independent-clock entry evidence and charged probes."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import ceil, isqrt
import json


def bern(p, x):
    return p if x else 1-p


def step(p, r, x, y, n=1):
    return bern(p+(x-p)*(1-r)**n, y)


def paths(p, r, n):
    for bits in product(range(2), repeat=n):
        mass = bern(p, bits[0])
        for x, y in zip(bits, bits[1:]):
            mass *= step(p, r, x, y)
        yield bits, mass


def evidence(u, v, r, n=4):
    """Enumerate all one-store action strings and full exit disclosures."""
    assert 0 < v < 1  # Every disclosed exit string has positive mass.
    bank = list(paths(u, r, n))
    count = 0
    for exits in product(range(2), repeat=n):
        for actions in product(range(2), repeat=2*n-1):
            cells = {}
            for ins, weight in bank:
                obs = [0]
                for j, action in enumerate(actions):
                    obs.append((obs[-1] | (action & ins[j//2])) * (1-exits[j//2]))
                masses = cells.setdefault(tuple(obs), [F(0), F(0)])
                masses[ins[-1]] += weight
            for obs, masses in cells.items():
                tests = [j for j, a in enumerate(actions)
                         if a and not obs[j] and not exits[j//2]]
                fills = [j for j in tests if obs[j+1]]
                posterior = masses[1] / sum(masses)
                forecast = u
                if tests:
                    k = tests[-1]
                    forecast += (obs[k+1]-u)*(1-r)**(n-1-k//2)
                assert posterior == forecast
                if not obs[-1]:
                    cap = u
                    if fills:
                        k = fills[-1]
                        assert k//2 < n-1
                        cap += (1-u)*(1-r)**(n-1-k//2)
                    assert posterior <= cap
                count += 1
    return count


def stationary(u, v, r):
    """Solve balance by substitution on the saturated store's five states."""
    mu = u*(1-v)*(1+v-r*v)/(u+v-r*u*v)
    pi = {(i, 1, 0): bern(u, i)*v for i in range(2)}
    pi[1, 0, 1] = u*(1-v)
    pi[0, 0, 1] = mu-u*(1-v)
    pi[0, 0, 0] = 1-v-mu
    assert sum(pi.values()) == 1 and min(pi.values()) >= 0

    def evolve(dist, censor=False):
        out = {}
        fillings = 0
        for (i, j, q), prob in dist.items():
            for a, b in product(range(2), repeat=2):
                z = (q | a) * (1-b)
                weight = prob*step(u, r, i, a)*step(v, r, j, b)
                if z and not q:
                    fillings += weight
                    if censor:
                        continue
                out[a, b, z] = out.get((a, b, z), 0)+weight
        return out, fillings

    check, flux = evolve(pi)
    assert check == pi and flux == r*v*mu
    # Begin at a fill, reject every later fill. Each end-empty mass
    # counts histories of precisely one possible most recent fill age.
    dist = {(1, 0, 1): F(1)}
    for k in range(1, 17):
        dist, _ = evolve(dist, True)
        empty = sum(w for (_, _, q), w in dist.items() if not q)
        bad = sum(w for (i, j, q), w in dist.items() if not q and not (i*j))
        discharge = 1-(1-r*v)**k
        keep = (1-r*(1-v))**k
        assert discharge*keep <= empty <= discharge
        err = (1-u)*(1-(1-r)**k)
        assert err <= bad/empty <= err/keep
    return str(mu)


def paid_calendar(m, r, u=F(1, 2), v=F(1, 2)):
    """Check the clock offsets and worst conditional chance at one cold probe."""
    length = 4 + ceil(1/(r*m))
    assert length-5 < 1/(r*m) <= length-4
    k = 1+isqrt(m-1)
    h, window = k*length+1, (m//4)*length
    period = m*length
    assert h+2 < window and 4*window <= period and r*window >= F(1, 8)
    dates = [x*length+a for x in range(2*m) for a in (0, 1, h+1)]
    assert len(dates) == len(set(dates))
    # Even a resident at the start of the quiet interval must first drain.
    mid = window//2
    lower = (u*(1-(1-r)**window) * v*(1-(1-r)**mid)
             * (1-v)*(1-(1-r)**(window-mid)) * (1-(1-r*v)**h))
    chances = []
    for i, j, q in product(range(2), repeat=3):
        if q and j:
            continue
        dead = step(v, r, j, 0, window)
        if q:
            # A live exit only on the probe date cannot leave it dead there.
            dead -= (1-r*v)**window
        chances.append(step(u, r, i, 1, window) * dead * (1-(1-r*v)**h))
    assert min(chances) >= lower > 0
    return dict(m=m, L=length, h=h, W=window, worst=round(float(min(chances)), 8))


def two_routes(epochs=4):
    """Exact fair-pair optimum at b=2, r=1/2, without exit disclosure."""
    masks = range(16)
    # Integer transition weights have row sum 4^4.
    kernel = [[3**(4-(x ^ z).bit_count()) for z in masks] for x in masks]

    @lru_cache(None)
    def solve(j, q, law):
        if j == 2*epochs:
            return (0, 0)
        move = j % 2 == 1 and j+1 < 2*epochs
        best = (0, 0)
        for action in (0, 1, 2):
            groups = {}
            admissions = fills = 0
            for x, w in enumerate(law):
                if not w:
                    continue
                admitted = action & (x >> 2) & ~q
                new = (q | admitted) & ~(x & 3)
                admissions += w*bool(admitted)
                fills += w*bool(new & ~q)
                groups.setdefault(new, [0]*16)[x] += w
            for new, post in groups.items():
                if move:
                    post = [sum(a*b for a, b in zip(row, post)) for row in kernel]
                a, f = solve(j+1, new, tuple(post))
                scale = 256 if move else 1
                admissions += F(a, scale)
                fills += F(f, scale)
            if admissions > best[0]:
                best = admissions, fills
        return best

    a, f = solve(0, 0, (1,)*16)
    rate, expected_fills = F(a, 32*epochs), F(f, 16)
    # Prefix of the age tail sum (2), averaging over all decision histories.
    tail, lower = F(0), F(0)
    for k in range(epochs):
        tail += 1-F(3, 4)**k
        lower += F(1, 2**(k+2))*max(0, 1-expected_fills*tail/epochs)
    assert F(1, 4) <= rate <= 1-lower
    if epochs == 4:
        assert rate == F(227008363, 536870912)
    return dict(epochs=epochs, rate=str(rate), expected_fills=str(expected_fills),
                states=solve.cache_info().currsize)


def replay():
    """Compare virtual occupancy to exact coarse sweeps on fine-clock paths."""
    cases = hidden = 0
    # Four epochs, two fine epochs per coarse epoch and two slots per epoch.
    n, gap = 4, 1
    stamps = [(k, b) for k in range(1, 2*n) for b in (1, 2)]
    masks = []
    for size in range(3):
        for changes in combinations(stamps, size):
            if size == 2 and changes[1][0]-changes[0][0] <= 2*(gap+1):
                continue
            for first in range(4):
                seq = [first]
                for k in range(1, 2*n):
                    seq.append(seq[-1] ^ sum(bit for t, bit in changes if t == k))
                masks.append(seq)

    def sweep(q, action, x):
        return int(bool(q or (action and x & 1)) and not (x & 2))

    for schedule in product(range(2), repeat=2*n):
        for seq in masks:
            actual = virtual = truth = 0
            hid = bad = violated = False
            for k in range(n):
                word = schedule[2*k:2*k+2]
                now, later = seq[2*k:2*k+2]
                for a in word:
                    suppress = actual and not virtual and not a
                    hid = hid or suppress
                    actual, truth = sweep(actual, a, now), sweep(truth, a, now)
                    virtual = 0 if suppress else actual
                    violated = violated or virtual != truth
                if (any(word) and not truth and now != later
                        and not any(schedule[2*k+2:2*k+2+2*gap])):
                    bad = True
                    break
                for a in word:
                    actual = sweep(actual, a, later)
            if not bad:
                assert not violated
                cases += 1
                hidden += bool(hid)
    assert hidden > 0
    return dict(cases=cases, masked=hidden)


if __name__ == "__main__":
    laws = [(F(1, 2), F(1, 2), F(1, 2)), (F(2, 3), F(1, 4), F(2, 5)),
            (F(1, 7), F(7, 8), F(1, 16))]
    print(json.dumps({
        "posterior_cells": sum(evidence(*law) for law in laws),
        "saturated_means": [stationary(*law) for law in laws],
        "paid": [paid_calendar(m, r) for m, r in
                 [(64, F(1, 512)), (80, F(1, 1000)), (256, F(1, 4096))]],
        "replay": replay(),
        "joint": two_routes(),
    }, sort_keys=True))

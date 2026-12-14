"""Exact signed residuals for one queue rule and every held competitor.

The held competitor is granted all past masks and the true queues.
It still chooses before the current innovation. Charges for successful
exit attempts are prepaid at admission. No epoch drains the queues.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product
import json

B = (1, 2, 4)
M = range(8)
W = (1, 5, 5, 5, 5, 5, 5, 1)
GRID = 32
SCALE = 32*GRID
# In a queue-rule state the names 1,2,4 are ranks in the current priority.
# In a held state they are the actual lanes. z is the previous live mask.
STATES = tuple((q, i, z) for q, i, z in product(M, B, M) if not q & z)
INDEX = {s: k for k, s in enumerate(STATES)}


@cache
def epoch(q, i, m, held):
    """Return the new state and setup, rejection, failure, admission charges."""
    order = B
    setup = rejected = failed = 0
    for _ in range(3):
        j = held
        if j is None:
            j = i if not q & i else next((b for b in order if not q & b), i)
        if j != i:
            setup += 1
        elif q & i:
            rejected += 1
        else:
            q |= i
        if held is None:
            order = tuple(sorted(order, key=lambda b: not b & q))
        q &= ~m
        failed += q.bit_count()
        i = j

    def relabel(mask):
        return sum(1 << k for k, b in enumerate(order) if mask & b)

    y = 3-setup-rejected
    return (relabel(q), relabel(i), relabel(m)), (setup, rejected, failed, y, 2*y+rejected+failed)


def audit(q, i, m, held):
    """Packet-ID replay with explicit attempts, no actual exit at prepayment."""
    initial = {j: -j for j in B if q & j}
    residents = dict(initial)
    served, dropped = set(), set()
    tested = {j: 0 for j in B}
    changes = failures = attempts = 0
    for offer in range(3):
        j = held
        if j is None:
            j = min(B, key=lambda k: (k in residents, k != i, -tested[k]))
        if j != i:
            changes += 1
            dropped.add(offer)
        else:
            attempts += 1
            if j in residents:
                dropped.add(offer)
            else:
                residents[j] = offer
        i = j
        for k in tuple(residents):
            attempts += 1
            if held is None:
                tested[k] += 1 << offer
            if m & k:
                served.add(residents.pop(k))
            else:
                failures += 1
    sets = (set(residents.values()), served, dropped)
    assert set.union(*sets) == set(initial.values()) | set(range(3))
    assert sum(map(len, sets)) == len(initial)+3
    order = sorted(B, key=lambda j: -tested[j])
    state = (sum(1 << order.index(j) for j in residents), 1 << order.index(i),
             sum(1 << order.index(j) for j in B if m & j))
    charged = attempts + len(residents) - len(initial)
    return state, (changes, len(dropped)-changes, failures, 3-len(dropped), charged)


def check_epochs():
    checks = 0
    for q, i, m, j in product(M, B, M, (*B, None)):
        dest, row = epoch(q, i, m, j)
        assert (dest, row) == audit(q, i, m, j)
        assert dest in INDEX
        if j is not None and not j & m:
            assert row[1] >= 1
        checks += 1
    assert checks == 768 and len(INDEX) == 81 and sum(W) == 32
    return checks


@cache
def choices(is_local, a, b):
    """Store signed one-epoch rewards and successor indices for each mask."""
    sign = -1 if is_local else 1
    table = []
    for q, i, old in STATES:
        actions = []
        for j in ((None,) if is_local else B):
            row = []
            for m in M:
                dest, (_, _, _, y, t) = epoch(q, i, m, j)
                row.append((INDEX[dest], sign*(b*t-a*y)))
            actions.append(row)
        table.append((old, actions))
    return table


def sweep(is_local, k, a, b, n):
    """Minimize the signed margin over legal actions and both grid endpoints.

    Values after h epochs have denominator SCALE**h. The initial mask is
    z at epoch -1. It is revealed to the held competitor before epoch 0.
    """
    table = choices(is_local, a, b)
    mass = 1
    value = [0]*len(STATES)
    for _ in range(n):
        previous, value = value, []
        for old, actions in table:
            candidates = []
            for branch in actions:
                terms = [mass*cost + previous[s] for s, cost in branch]
                fresh = sum(w*v for w, v in zip(W, terms))
                slope = 32*terms[old] - fresh
                candidates.append(GRID*fresh + min(k*slope, (k+1)*slope))
            value.append(min(candidates))
        mass *= SCALE
    initial = sum(W[z]*value[INDEX[0, 1, z]] for z in M)
    drift = min(x-SCALE*y for x, y in zip(value, previous))
    return F(initial, 32*mass), F(drift, mass)


def certify(lo, hi, a, b, n, start, drift=None):
    """One row covers all p in [lo/32, hi/32]. A drift extends it to E >= n."""
    rows = {}
    for role, local in enumerate((True, False)):
        values = [sweep(local, k, a, b, n) for k in range(lo, hi)]
        margin = min(v[0] for v in values)
        assert margin >= start[role] > 0
        row = {"initial": str(margin)}
        if drift is not None:
            gain = min(v[1] for v in values)
            assert gain >= drift[role] > 0
            row["step"] = str(gain)
        rows["recency" if local else "held"] = row
    return dict(p=[str(F(lo, GRID)), str(F(hi, GRID))], residual=[b, -a],
                epochs=n, extends=drift is not None, minima=rows)


def two_epochs():
    """An admissible mixed-age policy at p=1/2. Only epochs -1,0,1 matter."""
    totals = {"held": [0]*5, "recency": [0]*5}
    mass = 0
    for old, x, y in product(M, repeat=3):
        w = W[old]*(W[x]+32*(x == old))*(W[y]+32*(y == x))
        mass += w
        first = 1 if old & 1 else 2
        second = 1 if x & 1 else (2 if old & 2 else 4)
        for role, i, j in (("held", first, second), ("recency", None, None)):
            (q, k, z), a = epoch(0, 1, x, i)
            # Starting on A from empty, the first epoch leaves order ABC.
            assert z == x
            _, b = epoch(q, k, y, j)
            totals[role] = [s+w*(u+v) for s, u, v in zip(totals[role], a, b)]
    assert mass == 32*64**2
    out = {}
    for role, row in totals.items():
        out[role] = {key: str(F(v, mass))
                     for key, v in zip(("setup", "rejected", "failed",
                                        "deliveries", "attempts"), row)}
        out[role]["pooled"] = str(F(row[4], row[3]))
    assert out["held"]["pooled"] == "23645/8478"
    assert out["recency"]["pooled"] == "1809/646"
    assert F(23645, 8478) < F(1809, 646)
    assert out["held"]["deliveries"] == "4239/1024"
    assert out["recency"]["deliveries"] == "323/64"
    return out


def main():
    transitions = check_epochs()
    rows = []
    for n, a, b in ((1, 27, 10), (2, 29, 10), (3, 31, 10), (4, 16, 5), (5, 16, 5)):
        rows.append(certify(0, 8, a, b, n, (F(1, 8), F(1, 8))))
    rows.append(certify(0, 8, 10, 3, 6, (7, F(3, 10)), (F(1, 16), F(3, 2))))
    rows.append(certify(8, 16, 10, 3, 32, (21, 2), (F(3, 8), F(3, 4))))
    print(json.dumps(dict(epoch_checks=transitions, states=len(STATES), rows=rows,
                          two_epochs_at_half=two_epochs()),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O, assertions are the checks.")
    main()

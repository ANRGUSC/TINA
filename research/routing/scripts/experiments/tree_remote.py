"""Independent small audits. Uses only the Python standard library."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
import json
from math import prod


def delayed(epochs, lag, r):
    """Integrate failures by inclusion-exclusion. No hidden states or filters."""
    @cache
    def mass(yes, no):
        if no:
            bit = no & -no
            return mass(yes, no ^ bit) - mass(yes | bit, no ^ bit)
        if not yes:
            return F(1)
        last = yes.bit_length()
        prev = yes ^ (1 << (last - 1))
        if not prev:
            return F(1, 4)
        gap = last - prev.bit_length()
        return mass(prev, 0) * ((1 + (1 - r)**gap)/2)**2

    def value(t, pending, data, scan):
        # Values already include the probability of the cell. Dates start at zero.
        if t == epochs:
            return F(0)
        pairs = [(0, 1), (2, 3)]
        i = 1 << t
        choices = (0, 1)
        if scan is not None:
            choices = (t % 3 if t % 3 < 2 else scan,)
        vals = []
        for a in choices:
            gain = F(1)
            for b, (x, y) in enumerate(pairs):
                gain *= mass(data[x] + (i if b == a else 0), data[y])
            new = pending + (a,)
            if len(new) < lag:
                gain += value(t + 1, new, data, scan)
            else:
                date = t + 1 - lag
                for flag in (0, 1):
                    after = list(data)
                    after[pairs[new[0]][flag]] |= 1 << date
                    remember = scan
                    if scan is not None and not flag and date % 3 < 2:
                        remember = new[0]
                    gain += value(t + 1, new[1:], tuple(after), remember)
            vals.append(gain)
        return max(vals)

    return [value(0, (), (0,)*4, s)/epochs for s in (None, 0)]


def occupancy():
    """Enumerate actual command/observation prefixes. No exit disclosures."""
    # Two private relays, fair bits, r=1/2, four two-slot epochs.
    moves = [[3**(4 - (x ^ y).bit_count()) for y in range(16)] for x in range(16)]
    cells = 0
    distinct = set()

    def visit(s, q, fills, w):
        nonlocal cells
        if s and s % 2 == 0:
            w = [sum(m*p for m, p in zip(w, row)) for row in moves]
        posteriors = []
        for route, last in enumerate(fills):
            if q >> route & 1:
                continue
            prob = F(sum(m for x, m in enumerate(w) if x >> route & 1), sum(w))
            age = None if last is None else s//2 - last
            assert age is None or age > 0
            cap = F(1, 2) + (F(1, 2**(age+1)) if age else 0)
            assert prob <= cap
            posteriors.append(prob)
        cells += 1
        for a in (0, 1, 2):
            groups = {}
            for x, m in enumerate(w):
                if m:
                    nxt = (q | (a & x)) & ~(x >> 2)
                    groups.setdefault(nxt, [0]*16)[x] += m
            for nxt, sub in groups.items():
                if s == 6 and q == 3 and nxt == 0 and fills == (0, 2) and not a:
                    distinct.add(tuple(F(sum(m for x, m in enumerate(sub) if x & bit),
                                         sum(sub)) for bit in (1, 2)))
                if s < 7:
                    latest = tuple(s//2 if (nxt & ~q) >> j & 1 else old
                                   for j, old in enumerate(fills))
                    visit(s+1, nxt, latest, sub)

    visit(0, 0, (None, None), [1]*16)
    assert distinct == {(F(9, 16), F(3, 4))}
    return dict(cells=cells, simultaneous_drain=distinct.pop())


def replay(a, b, gap, keep_spacing=True, keep_deadline=True):
    """Close the single-store replay under arbitrary action words and flips.

    State at a group boundary consists of physical and true queues, two
    bits, remaining spacing ban and the deadline to reuse the route. Until
    a first error, the virtual queue equals the true one. Unseen redraws
    preserving a bit only restrict which flip paths are allowed.
    """
    def sweep(q, act, x):
        return int((q or (act and x & 1)) and not x & 2)

    @cache
    def futures(x, ban, length):
        if not length:
            return [([], x, ban)]
        out = []
        for y in range(4):
            if keep_spacing and y != x and (ban or y ^ x == 3):
                continue
            wait = ((gap+1)*a if keep_spacing and x != y else max(ban-1, 0))
            for seq, z, nxt in futures(y, wait, length-1):
                out.append(([x] + seq, z, nxt))
        return out

    start = (0, 0, 3, 0, 0)
    seen = {start: []}
    todo = [start]
    edges = 0
    for state in todo:
        actual, truth, x, ban, due = state
        for word in product((0, 1), repeat=b):
            if due == 1 and not any(word):
                continue
            remain = 0 if any(word) else max(due-1, 0)
            aq, tq = actual, truth
            for act in word:
                hide = aq and not tq and not act
                aq, tq = sweep(aq, act, x), sweep(tq, act, x)
                if (0 if hide else aq) != tq:
                    assert not remain
                    return dict(error=seen[state] + [(word, [x])])
            for seq, z, nxt in futures(x, ban, a):
                owed = remain
                if keep_deadline and any(word) and not tq and any(m != x for m in seq):
                    owed = gap
                end = aq
                for y in seq[1:]:
                    for act in word:
                        end = sweep(end, act, y)
                dest = end, tq, z, nxt, owed
                edges += 1
                if dest not in seen:
                    seen[dest] = seen[state] + [(word, seq)]
                    todo.append(dest)
    return dict(states=len(seen), transitions=edges)


def mixed_ages():
    """Unequal ages on a conflict star. Aggregate entire common-clock paths."""
    s = F(1, 3), F(1, 2), F(1, 4)
    law = [prod(p if x >> i & 1 else 1-p for i, p in enumerate(s)) for x in range(8)]
    cells, latest = {}, {}
    for x, y, z in product(range(8), repeat=3):
        mass = law[x] * ((x == y) + law[y]) * ((y == z) + law[z])/4
        for table, obs in ((cells, (x, y & 3, z & 1)),
                           (latest, ((x & 4) | (y & 2) | (z & 1)))):
            row = table.setdefault(obs, [F(0)]*4)
            for i in range(3):
                row[i] += mass * (z >> i & 1)
            row[3] += mass

    for (x, y, z), row in cells.items():
        bit = (z, y >> 1, x >> 2)
        w, prefix = F(1), F(1)
        for i, flag in enumerate(bit):
            assert row[i]/row[3] == s[i] + w * (flag - s[i])
            prefix *= s[i] if flag else 1-s[i]
            if i < 2:
                visible_change = (z != y & 1, y != x & 3)[i]
                w = F(0) if visible_change else w/(1 + prefix)
    values = [sum(max(a, b+c) for a, b, c, _ in table.values()) for table in (cells, latest)]
    assert values == [F(163, 192), F(323, 384)]
    return dict(cells=len(cells), history_and_snapshot=values)


def star(independent, idle):
    """Physical balance from empty. The controller uses only the two counts."""
    masks = list(product(range(2), repeat=3))
    states = [(x, (0, 0, 0)) for x in masks]
    rows, rewards = [], []
    for x, q in states:
        row = Counter()
        reward = [0, 0]
        for y in masks:
            w = (3**sum(a == b for a, b in zip(x, y)) if independent else
                 1 + 8 * (x == y))
            n = sum(q[1:])
            centre = (n > q[0] if y[0] else
                      n == 2 and not q[0] and (independent or not x[0]))
            leaf = not centre and not (idle and n == 2)
            command = (centre, leaf, leaf)
            z = list(q)
            total = 0
            for _ in range(2):
                for i in range(3):
                    z[i] |= int(command[i])
                    reward[1] += w * (command[i] + z[i])
                    if z[i] and y[i]:
                        z[i] = 0
                        total += 1
            reward[0] += w * total
            other = total - y[0] * (2 if centre else q[0])
            assert (2 - other//2 if leaf else n - other) == sum(z[1:])
            out = y, tuple(z)
            if out not in states:
                states.append(out)
            row[states.index(out)] += w
        den = sum(row.values())
        rows.append({i: F(w, den) for i, w in row.items()})
        rewards.append([F(w, 2*den) for w in reward])

    size = len(rows)
    mat = [[F(1)]*(size+1)] + [[p.get(i, F(0)) - int(i == j)
                                for j, p in enumerate(rows)] + [F(0)]
                               for i in range(1, size)]
    for i in range(size):
        k = next(k for k in range(i, size) if mat[k][i])
        mat[i], mat[k] = mat[k], mat[i]
        mat[i] = [x / mat[i][i] for x in mat[i]]
        for j in range(size):
            if j != i and mat[j][i]:
                mat[j] = [x - mat[j][i]*y for x, y in zip(mat[j], mat[i])]
    pi = [row[-1] for row in mat]
    assert min(pi) >= 0 and sum(pi) == 1
    for i in range(size):
        assert sum(w*p.get(i, 0) for w, p in zip(pi, rows)) == pi[i]
    return [sum(w*v for w, v in zip(pi, col)) for col in zip(*rewards)]


if __name__ == "__main__":
    ack = delayed(8, 2, F(1, 2))
    assert ack == [F(2313953, 8388608), F(33011, 131072)]
    fix = [star(False, False), star(True, False), star(False, True)]
    assert fix == [[F(1791, 1600), F(6083, 1600)], [F(48161, 43120), F(165829, 43120)],
                   [F(1763, 1600), F(5823, 1600)]]
    mesh = [replay(a, b, j) for a, b, j in [(2, 2, 2), (3, 3, 4), (4, 2, 3)]]
    assert all("error" not in check for check in mesh)
    failures = [replay(2, 2, 2, hold, not hold)["error"] for hold in (False, True)]
    print(json.dumps(dict(ack=ack, clk=occupancy(), fix=fix, hard=mixed_ages(),
                          mesh=mesh, missing_exclusions=failures), default=str, sort_keys=True))

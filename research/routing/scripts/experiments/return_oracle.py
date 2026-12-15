"""Exact forward Bellman checks on all loopless matroids on five and six labels."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations
import json


@cache
def subsets(mask):
    out = [mask]
    while out[-1]:
        out.append((out[-1] - 1) & mask)
    return tuple(out)


@cache
def atoms(mask):
    return tuple(1 << j for j in range(mask.bit_length()) if mask >> j & 1)


@cache
def relabellings(n):
    return tuple(tuple(sum(p[j] for j in range(n) if a >> j & 1)
                       for a in range(1 << n))
                 for p in permutations(atoms((1 << n) - 1)))


def orbit(n, menu):
    return {frozenset(p[m] for m in menu) for p in relabellings(n)}


def extend(n, menu, k):
    """Add independent (k+1)-sets to a rank k truncation."""
    bases = [a for a in menu if a.bit_count() == k]
    top = [b for b in range(1 << n) if b.bit_count() == k + 1
           and all(b ^ i in menu for i in atoms(b))]
    index = {b: 1 << j for j, b in enumerate(top)}
    needs = [set(sum(index.get(a | i, 0) for i in atoms(b & ~a)) for a in bases)
             for b in top]
    # If b is selected, every old basis must augment by an element of b.
    # Prune when no possible choice remains, leaving all undecided bits on.
    def visit(j, possible, obligations):
        if j == len(top):
            if possible:
                yield menu.union(b for b in top if possible & index[b])
            return
        rest = possible ^ (1 << j)
        if all(group & rest for group in obligations):
            yield from visit(j + 1, rest, obligations)
        if all(group & possible for group in needs[j]):
            yield from visit(j + 1, possible, obligations | needs[j])

    yield from visit(0, (1 << len(top)) - 1, set())


def matroids(n):
    """Every loopless matroid starts with the same rank-one truncation."""
    level = [frozenset((0, *atoms((1 << n) - 1)))]
    for k in range(1, n + 1):
        yield from level
        seen, following = set(), []
        for menu in level:
            for child in extend(n, menu, k):
                if child not in seen:
                    following.append(child)
                    seen.update(orbit(n, child))
        level = following


def transversal(n):
    """Add one source with any nonempty neighborhood, retaining idle options."""
    level = [frozenset([0])]
    seen = set(level)
    for _ in range(n):
        following = []
        for menu in level:
            for row in range(1, 1 << n):
                child = menu.union(a | i for a in menu for i in atoms(row & ~a))
                if child not in seen:
                    following.append(child)
                    seen.update(orbit(n, child))
        level = following
    return seen


@cache
def tables(n):
    full = (1 << n) - 1
    states = [(f << n) | u for f in subsets(full) for u in subsets(full ^ f)]
    rows = []
    for x in states:
        f, u = x >> n, x & full
        unknown = full ^ f ^ u
        start = tuple((g << n) | (f ^ u ^ g) for g in subsets(f | u) if g != f)
        nexts = []
        for d in subsets(unknown):
            fallout = tuple(x | g << n | (d ^ g) for g in subsets(d) if g)
            nexts.append((d, x | d, fallout))
        probes = tuple((x | i << n, x | i) for i in atoms(unknown))
        holds = tuple((f << n) | t for t in subsets(u))
        rows.append((x, f.bit_count(), u, start, nexts, probes, holds))
    return rows


@cache
def product(probs):
    n = len(probs)
    mass = [0] * (1 << (2*n))
    for x, *_ in tables(n):
        weight = 1
        for j, s in enumerate(probs):
            p, d = s.numerator, s.denominator
            weight *= (d - p if x >> (n+j) & 1 else p if x >> j & 1 else d)
        mass[x] = weight
    return mass


class Forward:
    def __init__(self, n, menu, *, symmetric=False):
        self.n = n
        self.symmetric = symmetric
        # With a common s the relabellings preserving the menu preserve
        # every prefix and full value. Keep the largest code in each orbit.
        labels = range(1 << n)
        group = [p for p in relabellings(n) if all(p[m] in menu for m in menu)] \
            if symmetric else [labels]
        rep = {x: max((p[x >> n] << n) | p[u] for p in group)
               for x, _, u, *_ in tables(n)}
        self.mult = Counter(rep.values())
        self.starts, self.moves, self.states = [], set(), []
        for x, fail, u, start, nexts, probes, holds in tables(n):
            if rep[x] == x:
                branches = tuple((rep[f], rep[l], (l ^ x).bit_length()-1) for f, l in probes)
                self.states.append((x, branches, tuple(rep[h] for h in holds)))
                if u in menu:
                    self.starts.append((x, fail, u.bit_count(), tuple(rep[z] for z in start)))
            # Group simultaneous sends by their newly observed labels d.
            # Holding u fixed, repeated live sends change only the reward.
            sizes = {}
            for a in menu:
                d = a & ~u
                sizes[d] = max(sizes.get(d, 0), a.bit_count())
            for d, y, fallout in nexts:
                if d in sizes and rep[y] == y:
                    self.moves.add((rep[x], y, sizes[d], tuple(sorted(rep[z] for z in fallout))))
        self.moves = sorted(self.moves)

    def step(self, prev, mass, b, price, unit, counts, caps, *, tight=None):
        """Values include their unconditional mark mass, so no division is needed."""
        earn = unit * price.numerator
        cost = unit * b * price.denominator
        scaled = [(cost*cap.numerator, cap.denominator) for cap in caps]
        prefix = [None] * len(prev)
        for x, fail, size, changed in self.starts:
            prefix[x] = earn*size - cost*fail + sum(prev[y] for y in changed)
        # Advance one simultaneous slot at a time. A prefix has already
        # received the continuation values on every earlier disagreement.
        edges = [(x, y, earn*size + sum(prev[z] for z in changed))
                 for x, y, size, changed in self.moves]
        for _ in range(1, b):
            following = [None] * len(prev)
            for x, y, add in edges:
                if prefix[x] is not None:
                    score = prefix[x] + add
                    if following[y] is None or following[y] < score:
                        following[y] = score
            prefix = following
        # The remaining redraw event agrees through all b slots.
        exact = [None] * len(prev)
        values = [0] * len(prev)
        signs = strict = sharp = 0
        for x, _, _ in self.states:
            if prefix[x] is not None:
                exact[x] = prefix[x] + prev[x]
        for x, probes, holds in self.states:
            best = max(exact[h] for h in holds if exact[h] is not None) * mass[x]
            for dead, live, _ in probes:
                best = max(best, values[dead] + values[live])
            values[x] = best
            if tight is not None:
                tight[x] = ([l for d, l, _ in probes if values[d]+values[l] == best],
                            [h for h in holds if exact[h] is not None and exact[h]*mass[x] == best])
            for dead, live, j in probes:
                signs += self.mult[x]
                num, den = scaled[j]
                loss = (best - values[dead] - values[live]) * den
                assert 0 <= loss <= mass[x]*num
                if loss == mass[x]*num:
                    sharp += self.mult[x]
                if values[dead]*mass[x] > best*mass[dead]:
                    counts["dead_violations"] += self.mult[x]
                if values[live]*mass[x] < best*mass[live]:
                    counts["live_violations"] += self.mult[x]
        for x, _, holds in self.states:
            best = values[x]
            for h in holds:
                if h != x and exact[h] is not None and exact[h]*mass[x] == best:
                    strict += self.mult[x]
                    if values[h] != exact[h]*mass[h]:
                        counts["return_violations"] += self.mult[x]
        counts['sign_pairs'] += signs
        counts['sharp_probe_caps'] += sharp
        counts['smaller_unions'] += strict
        return values

    def run(self, probs, b, price, counts, steps=4):
        assert len(probs) == self.n and (not self.symmetric or len(set(probs)) == 1)
        mass = product(tuple(probs))
        v, unit = [0] * len(mass), 1
        counts['settings'] += 1
        for t in range(1, steps + 1):
            caps = [(1-s)*(1-(1-s)**t)/s for s in probs]
            v = self.step(v, mass, b, price, unit, counts, caps)
            unit *= mass[0]
        scale = unit * b * price.denominator // mass[0]
        return v, mass, scale


def matching_menu(rows):
    """Form a menu by explicitly building source assignments."""
    menu = {0}
    for row in rows:
        menu |= {a | i for a in menu for i in atoms(row & ~a)}
    return frozenset(menu)


def initial_losses(rows):
    menu = matching_menu(rows)
    n = max(rows).bit_length()
    v, mass, scale = Forward(n, menu).run([Q(1, 2)]*n, 10, Q(63, 50), Counter(), 2)
    return (Q(v[0], scale*mass[0]),
            [Q(v[0]-v[i]-v[i << n], scale*mass[0]) for i in atoms((1 << n) - 1)])


def unequal():
    """Verify a candidate gain and bias directly in all labelled equations."""
    p, s = Q(9, 10), Q(1, 10)
    law = p, s, s
    gain, b, price = Q(13, 5), 10, Q(3)
    game = Forward(3, frozenset(range(8)))
    # Bias when A is failed, by (number of failed B,C, number of live B,C).
    failed = {(0, 0): Q(-18, 5), (0, 1): Q(-962, 545),
              (0, 2): Q(18636080794, 33907073085), (1, 0): Q(-7312, 545),
              (1, 1): Q(-43301075134, 3767452565), (2, 0): Q(-787395036206, 33907073085)}
    mass = product(law)
    bias = [0] * len(mass)
    for x, _, _ in game.states:
        f, l = x >> 3, x & 7
        j, k = (f >> 1).bit_count(), (l >> 1).bit_count()
        up, down = failed[j, 0] + 4, failed[j, k]
        bias[x] = up if l & 1 else down if f & 1 else p*up + (1-p)*down

    assert bias[0] == 0
    weighted = [b*w*m/mass[0] for w, m in zip(bias, mass)]
    counts, tight = Counter(), {}
    nxt = game.step(weighted, mass, b, price, 1, counts,
                    [(1-u)/u for u in law], tight=tight)
    for x, _, _ in game.states:
        assert nxt[x] == b*mass[x]*(bias[x] + gain)
        # All maximizing actions, classified by probe or by exact hold union.
        f, l = x >> 3, x & 7
        if f & 1:
            assert tight[x] == ([], [x])
        elif l & 1:
            assert tight[x] == ([], [(f << 3) | 1])
        else:
            assert tight[x] == ([x | 1], [])

    # Replay a tight hold with A failed, B and C working. Observe the full
    # simultaneous batch even on the first slot with a surprise.
    schedule = (0, 2) + (6,)*8
    total = -1 + price*sum(a.bit_count() for a in schedule)/b
    for dead in subsets(7):
        seen = 1
        for a in schedule:
            seen |= a
            if (seen & dead) != 1:
                break
        x = ((dead & seen) << 3) | (seen & ~dead)
        total += bias[x]*mass[(dead << 3) | (7 ^ dead)]/mass[0]
    assert total == gain + bias[14]
    assert bias[14] > bias[6] > bias[7]
    assert counts['dead_violations'] == counts['live_violations'] == 1
    assert counts['return_violations'] == 0 and counts['smaller_unions'] == 5
    return {'gain': str(gain), 'bias': [str(bias[x]) for x in (14, 6, 7)], 'checks': counts}


def check_matroids(n):
    menus, matching = list(matroids(n)), transversal(n)
    other = [menu for menu in menus if menu not in matching]
    assert (len(menus), len(other)) == {5: (21, 0), 6: (60, 2)}[n]
    if n == 6:
        for menu, (k, excluded) in zip(other, [(2, {3, 12, 48}), (3, {7, 25, 42, 52})]):
            expected = frozenset(a for a in range(64) if a.bit_count() <= k and a not in excluded)
            assert menu in orbit(n, expected)

    counts = Counter()
    for menu in menus:
        game = Forward(n, menu, symmetric=True)
        for s in (Q(1, 4), Q(1, 2), Q(2, 3), Q(9, 10)):
            for b in (2, 3, 10, 18):
                for factor in (1, Q(63, 50), 4):
                    game.run([s]*n, b, factor*(1-s)/s, counts)
    assert counts['dead_violations'] == counts['live_violations'] == 0
    assert counts['return_violations'] == 0
    assert counts['sign_pairs'] == 4*n*3**(n-1)*counts['settings']
    assert counts['smaller_unions'] == {5: 393638, 6: 4061171}[n]
    return {'matroids': len(menus), 'matching': len(menus)-len(other), **counts}


def recheck():
    """A tight hold may require a return probe that fits in a repeat slot."""
    law = (Q(3, 4), Q(3, 4), Q(1, 6))
    b, price, gain = 6, Q(4), Q(703, 208)
    game = Forward(3, matching_menu((3, 4)))
    mass = product(law)
    weights = (0, 337851, 337851, 337851, 681363, 737988, 737988, 606140,
               -1013553, -332613, 511488, 1133532, -1013553, -332613, 511488,
               1133532, -3056373, -1354644, -2549901, -2218258, -2218258,
               -2218258, -3544830, -2863890, -3544830, -2863890, -5587650)
    bias = [0] * len(mass)
    for (x, _, _), w in zip(sorted(game.states), weights, strict=True):
        bias[x] = Q(w, 544752)
    weighted = [b*w*m/mass[0] for w, m in zip(bias, mass)]
    counts, tight = Counter(), {}
    nxt = game.step(weighted, mass, b, price, 1, counts,
                    [(1-u)/u for u in law], tight=tight)
    for x, _, _ in game.states:
        assert nxt[x] == b*mass[x]*(bias[x] + gain)
    assert tight[7] == ([], [7, 6, 5])
    assert tight[5] == ([7], []) and tight[6] == ([7], [])
    assert counts['return_violations'] == 2
    loss = bias[5] - bias[7]
    assert loss == Q(16481, 68094) and bias[6] == bias[5]
    for last in (5, 6):
        schedule = (1,) + (5,)*4 + (last,)
        total = price*sum(a.bit_count() for a in schedule)/b
        for dead in subsets(7):
            seen = 0
            for a in schedule:
                seen |= a
                if seen & dead:
                    break
            x = ((dead & seen) << 3) | (seen & ~dead)
            total += bias[x]*mass[(dead << 3) | (7 ^ dead)]/mass[0]
        assert total == gain + bias[7]
    return {'gain': str(gain), 'loss_without_recheck': str(loss)}


def main():
    assert len(list(matroids(4))) == 9
    ab, gaps = initial_losses((3, 12, 21))  # AB, CD, ACE
    assert ab == Q(3283, 3200) and gaps == [0, 0, 0, 0, Q(359, 8000)]
    triangle = (56, 38, 21)  # DEF, BCF, ACE
    assert 11 in matching_menu(triangle)  # ABD
    score, losses = initial_losses(triangle)
    assert score == Q(8781, 8000)
    assert losses == [Q(1, 8000), Q(1, 8000), 0, Q(1, 8000), 0, 0]

    # E can be used only by itself. This downward-closed menu fails augmentation.
    edge = Forward(5, frozenset((*range(16), 16)))
    zero = Counter()
    edge.run([Q(1, 4), Q(1, 2), Q(2, 3), Q(9, 10), Q(1, 3)], 3, Q(0), zero)
    assert zero['sharp_probe_caps'] == zero['sign_pairs'] == 1620
    print(json.dumps({'common': {n: check_matroids(n) for n in (5, 6)},
                      'AB_CD_ACE': {'value': str(ab), 'E_loss': str(gaps[-1])},
                      'DEF_BCF_ACE': {'value': str(score), 'losses': list(map(str, losses))},
                      'stationary_unequal': unequal(), 'recheck': recheck(), 'zero_price': zero}, sort_keys=True))


if __name__ == '__main__':
    main()

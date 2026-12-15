"""Finite Bellman checks for returning to a schedule after an unobserved redraw."""

import json
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import lcm


def mask(labels):
    return sum(1 << (ord(i) - ord("A")) for i in set(labels))


def matchings(neighborhoods):
    # Enumerate all assignments. Duplicated targets collapse to a smaller legal send.
    return sorted({mask("".join(row))
                   for row in product(*[["", *n] for n in neighborhoods])})


def iid(d, p):
    a, t = p.as_integer_ratio()
    return tuple(a**x.bit_count() * (t - a)**(d - x.bit_count()) for x in range(1 << d))


def step(neighborhoods, b, price, weights, previous):
    """Optimize one hold plus earlier probes, with all simultaneous tests kept together."""
    menu = matchings(neighborhoods)
    bits = [i for i in menu if i.bit_count() == 1]
    masks = range(len(weights))
    assert len(weights) == (1 << len(bits)) and min(weights) > 0
    total = sum(weights)
    values, holds, probes = {}, {}, {}
    # Use integer multiples of 1/(scale * total) inside the schedule search.
    scale = lcm(price.denominator * b, *(v.denominator for v in previous.values()))
    old = {x: int(v * scale) for x, v in previous.items()}
    reward = price.numerator * (scale // (b * price.denominator)) * total

    @cache
    def mass(f, live):
        return sum(w for x, w in enumerate(weights) if not x & f and x & live == live)

    @cache
    def disagree(f, seen, send):
        # On opening, residents retry simultaneously with the first sends.
        tested = f | send
        cost = 0
        for x, w in enumerate(weights):
            if seen is not None and (x & f or x & seen != seen):
                continue
            if x & f or send & ~x:
                observed = tested | (seen or 0)
                cost += w * old.get((observed & ~x, observed & x), 0)
        return cost

    @cache
    def schedule(f, live, seen, remaining):
        # All fresh contributions carry their original (unconditional) weights.
        # Every slot earns the full copy reward, even after a fresh disagreement.
        if not remaining:
            return mass(f, seen) * old.get((f, seen), 0), ()
        best = None
        for send in menu:
            if send & ~live:
                continue
            value, tail = schedule(f, live, (seen or 0) | send, remaining - 1)
            value += disagree(f, seen, send) + reward * send.bit_count()
            if best is None or value > best[0]:
                best = value, (send,) + tail
        return best

    for f in reversed(masks):
        for live in reversed(masks):
            if f & live:
                continue
            x = f, live
            h, path = schedule(f, live, None, b)
            holds[x] = Q(h, scale * total) - f.bit_count(), path
            probes[x] = {}
            for i in bits:
                if (f | live) & i:
                    continue
                fail, success = (f | i, live), (f, live | i)
                probes[x][i] = (mass(*fail) * values[fail] + mass(*success) * values[success]) / mass(*x)
            values[x] = max([holds[x][0], *probes[x].values()])
    return values, holds, probes


def replay(f, path, price, weights, previous):
    """Independently score a fixed path by running it against every fresh mask."""
    continuation = silent = 0
    for x, w in enumerate(weights):
        tested = f
        for send in path:
            tested |= send
            if (f & x) or (send & ~x):
                break
        else:
            silent += w
        continuation += w * previous.get((tested & ~x, tested & x), 0)
    copy = price * sum(a.bit_count() for a in path) / len(path) - f.bit_count()
    return copy + Q(continuation, sum(weights)), Q(silent, sum(weights))


def single():
    v = {}
    for _ in range(2):
        v, h, probes = step(("A",), 2, Q(1), iid(1, Q(1, 2)), v)
        assert v == {(0, 0): 0, (0, 1): 1, (1, 0): -1}
        assert probes[0, 0][1] == h[0, 0][0] == 0
    return dict(empty=v[0, 0], live=v[0, 1], failed=v[1, 0])


def asymmetric():
    graph = ("AB", "CD", "ACE")
    menu = matchings(graph)
    assert mask("BDE") in menu and mask("ABE") not in menu and mask("CDE") not in menu
    losses = {Q(1, 4): Q(243, 65536), Q(1, 2): Q(359, 8000),
              Q(2, 3): Q(24431, 9841500), Q(9, 10): Q(5427, 50000000)}
    results = {}
    edges = proper = 0
    for p, expected_loss in losses.items():
        weights = iid(5, p)
        price = Q(63, 50) * (1 - p) / p
        v = {}
        for n in (1, 2):
            old = v
            v, h, probes = step(graph, 10, price, weights, old)
            assert len(v) == 243
            for (f, live), value in v.items():
                for bit in probes[f, live]:
                    assert v[f | bit, live] <= value <= v[f, live | bit]
                    edges += 1
                score, path = h[f, live]
                if score != value:
                    continue
                union = 0
                for send in path:
                    union |= send
                if union != live:
                    assert v[f, union] == value
                    assert replay(f, path, price, weights, old)[0] == value
                    proper += 1
            root = v[0, 0]
            assert all(probes[0, 0][mask(i)] == root for i in "ABCD")
            loss = root - probes[0, 0][mask("E")]
            assert loss == (expected_loss if n == 2 else 0)
            if p == Q(1, 2):
                assert root == (Q(923, 1600) if n == 1 else Q(3283, 3200))
        results[str(p)] = dict(price=price, value=root, first_E_loss=loss)
        if p == Q(2, 3):
            f, live, used = mask("A"), mask("BCDE"), mask("BCD")
            delayed = (mask("BC"),) + (used,) * 9
            best, silence = replay(f, delayed, price, weights, old)
            full, same = replay(f, (used,) * 10, price, weights, old)
            assert h[f, live] == (best, delayed)
            assert v[f, live] == v[f, used] == best == Q(285461, 243000)
            assert silence == same == Q(8, 81)
            assert best - Q(827, 1000) == Q(169, 486)
            assert full - Q(89, 100) == Q(121, 486)
            assert best - full == Q(2897, 81000)
            results[str(p)].update(delayed=best, immediate=full, silence=silence)
    assert (edges, proper) == (3240, 104)
    return dict(iid=results, unmarked=edges, proper_returns=proper)


def correlated():
    graph = ("AB", "C")
    price = Q(2)
    weights = [9 if x.bit_count() == 2 else 1 for x in range(8)]
    one, _, _ = step(graph, 2, price, weights, {})
    v, _, probes = step(graph, 2, price, weights, one)
    a, b, c = map(mask, "ABC")
    live = a | b
    assert one[0, a] == Q(5, 2) and one[0, live] == 2
    assert v[0, live] == Q(69, 16) and probes[0, live][c] == Q(289, 80)
    paths = {path: replay(0, path, price, weights, one)[0]
             for path in product((0, a, b), repeat=2)}
    assert max(paths.values()) == v[0, live]
    assert {k for k, x in paths.items() if x == v[0, live]} == {(a, a), (b, b)}
    for i, j in ((a, b), (b, a)):
        assert paths[i, j] == Q(135, 32)
        assert v[0, i] == probes[0, i][c] == Q(77, 16)
        assert probes[0, i][j] == Q(721, 160)
        assert v[0, i] - paths[i, i] == Q(1, 2)
        assert v[0, i] - probes[0, i][j] == Q(49, 160)
    return dict(repeat=paths[a, a], alternate=paths[a, b], at_A=v[0, a],
                recheck_B=probes[0, a][b], probe_C_at_AB=probes[0, live][c])


if __name__ == "__main__":
    print(json.dumps(dict(single=single(), asymmetric=asymmetric(), correlated=correlated()),
                     default=str, sort_keys=True))

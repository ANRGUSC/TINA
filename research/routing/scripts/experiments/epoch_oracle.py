"""Nine-offer cross-check by exhaustive unmerged observation histories."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from operator import mul


PORTS = range(3)
MASKS = tuple(''.join(bits) for bits in product('01', repeat=3))  # ABC
WEIGHT = {m: 1 if m in ('000', '111') else 5 for m in MASKS}
WORDS = tuple(product(MASKS, repeat=3))
ROUTES = tuple(product(PORTS, repeat=3))
EXPECTED = {
    F(0): (F(115, 32), F(1843, 1024)),
    F(1, 2): (F(2856989471, 1073741824), F(42711, 32768)),
    F(9, 10): (F(3755816341743, 3355443200000), F(745559, 819200)),
    F(31, 32): (F(905716053274091, 1125899906842624), F(7071351, 8388608)),
    F(1): (F(21, 32), F(13, 16)),
}


def replay(word, routes):
    """Track packet IDs for a fixed held triple or one of two slot rules."""
    queue = [None] * 3
    installed = 0
    lost, delivered = set(), set()
    for t in range(9):
        if isinstance(routes, tuple):
            route = routes[t // 3]
        else:
            full = tuple(packet is not None for packet in queue)
            route = min(PORTS, key=lambda i: (full[i], i != installed, i))
            if routes == 'h' and t == 3 and full == (True, True, False):
                assert installed == 1
                route = installed
        if route != installed or queue[route] is not None:
            lost.add(t)
        else:
            queue[route] = t
        installed = route
        for i, live in enumerate(word[t // 3]):
            if live == '1' and queue[i] is not None:
                delivered.add(queue[i])
                queue[i] = None
    delivered.update(packet for packet in queue if packet is not None)
    assert not (lost & delivered) and lost | delivered == set(range(9))
    return len(lost)


def held(p, losses):
    """Sum raw traces under each full report prefix. No queue feedback."""
    a, b = p.as_integer_ratio()
    transition = {x: {y: 32*a*(x == y) + (b-a)*WEIGHT[y]
                      for y in MASKS} for x in MASKS}
    denominator = 32*(32*b)**5
    cells, traffic = defaultdict(list), defaultdict(int)
    for z, u, v, x, y, m in product(MASKS, repeat=6):
        weight = (WEIGHT[z] * transition[z][u] * transition[u][v] *
                  transition[v][x] * transition[x][y] * transition[y][m])
        if not weight:
            continue
        initial = z + u[:2] + v[0]
        first = x[0] + v[1] + u[2]
        second = y[0] + x[1] + v[2]
        cells[initial, first, second].append((weight, losses[x, y, m]))
        traffic[x, y, m] += weight
    assert sum(traffic.values()) == denominator
    assert len(cells) == (8 if p == 1 else 4096)
    assert all(len(rows) == (1 if p == 1 else 64) for rows in cells.values())
    # Marginalize the unobserved prehistory independently for the slot search.
    words = {(x, y, m): WEIGHT[x]*transition[x][y]*transition[y][m]
             for x, y, m in WORDS if transition[x][y]*transition[y][m]}
    assert traffic == {word: w*(32*b)**3 for word, w in words.items()}

    choices = {}
    updates = defaultdict(set)
    for h, rows in cells.items():
        updates[h[:1]].add(h[:2])
        updates[h[:2]].add(h)
        weights, vectors = zip(*rows)
        scores = [sum(map(mul, weights, column)) for column in zip(*vectors)]
        for i, j in product(PORTS, repeat=2):
            offset = 9*i + 3*j
            choices[h, (i, j)] = tuple(scores[offset:offset+3])

    # Minimize over the next route separately at each child, then add.
    for d in (1, 0):
        for h, children in updates.items():
            if len(h) == d+1:
                for prefix in product(PORTS, repeat=d):
                    choices[h, prefix] = tuple(
                        sum(min(choices[child, prefix + (i,)]) for child in children)
                        for i in PORTS)
    cost = sum(min(row) for (_, prefix), row in choices.items() if not prefix)
    return F(cost, denominator), words, choices, denominator


def collision(choices, denominator):
    """Joint excess losses at p=1/2, in units of 2^(-30) packets."""
    rows = {}
    for middle in ('000', '100'):
        reports = ('001000', middle, '001')
        for d in PORTS:
            h = reports[:d+1]
            scores = choices[h, (2, 0)[:d]]
            margins = [F((v-min(scores))*2**30, denominator) for v in scores]
            assert all(r.denominator == 1 for r in margins)
            rows[' '.join(h)] = list(map(int, margins))
    assert rows == {
        '001000': [22362235, 40775135, 0],
        '001000 000': [0, 57380, 352875],
        '001000 100': [0, 285760, 395200],
        '001000 000 001': [106075, 28175, 0],
        '001000 100 001': [8500, 0, 1125],
    }
    return rows


def local(traffic):
    """Branch on all three actions, then on every induced queue history."""
    words, weights = zip(*traffic.items())
    live = [[int(word[t][::-1], 2) for word in words] for t in PORTS]

    def solve(slot, installed, queue, support):
        # On the final offer, staying loses exactly when the route is full.
        if slot == 8:
            return sum(weights[k] for k in support) if queue & (1 << installed) else 0
        mask = live[slot // 3]
        mass = sum(weights[k] for k in support)
        values = []
        for i in PORTS:
            filled = queue | (1 << i) if i == installed else queue
            groups = defaultdict(list)
            for k in support:
                groups[filled & ~mask[k]].append(k)
            cost = mass if i != installed or queue & (1 << i) else 0
            values.append(cost + sum(solve(slot+1, i, q, group)
                                     for q, group in groups.items()))
        return min(values)

    return F(solve(0, 0, 0, range(len(words))), sum(weights))


def main():
    losses = {word: tuple(replay(word, a) for a in ROUTES) for word in WORDS}
    rules = {r: {word: replay(word, r) for word in WORDS} for r in ('g', 'h')}
    cases = []
    for p, expected in EXPECTED.items():
        remote, traffic, choices, denominator = held(p, losses)
        queue = local(traffic)
        assert (remote, queue) == expected
        g, h = (F(sum(w * rules[r][word] for word, w in traffic.items()),
                  sum(traffic.values())) for r in ('g', 'h'))
        assert g - h == (15 - 1310*p + 15*p*p)/8192
        assert min(g, h) == queue
        if p == F(1, 2):
            margins = collision(choices, denominator)
        cases.append(dict(p=str(p), R=str(remote), Q=str(queue), g=str(g), h=str(h)))
    print(json.dumps({'drops': cases, 'traces_per_case': 8**6,
                      'held_packet_replays': len(WORDS)*len(ROUTES),
                      'joint_excess_times_2_pow_30_at_half': margins},
                     sort_keys=True, indent=2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    main()

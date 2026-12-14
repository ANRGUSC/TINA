"""Exact one- and two-epoch attempt controls. Run with Python 3."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json

W = (1, 5, 5, 5, 5, 5, 5, 1)
ROUTES = (1, 2, 4)
FLOORS = (Q(1, 2), Q(3, 4), Q(9, 10))


def slot(q, installed, action, mask):
    stay = int(installed == action)
    before = q | action if stay else q
    left = before & ~mask
    return left, before.bit_count() - left.bit_count(), stay + before.bit_count()


def held(mask, commands):
    q = y = t = 0
    installed = 1
    for action in commands:
        for _ in range(3):
            q, dy, dt = slot(q, installed, action, mask)
            installed = action
            y += dy
            t += dt
    return y + q.bit_count(), t + q.bit_count()


def trial(mask, slots):
    """Probe in order and change on every full installed queue."""
    q = y = t = 0
    installed = 1
    for _ in range(slots):
        action = {1: 2, 2: 4, 4: 1}[installed] if q & installed else installed
        q, dy, dt = slot(q, installed, action, mask)
        y += dy
        t += dt
        installed = action
    return y + q.bit_count(), t + q.bit_count()


def frozen_held():
    points = {(0, 0)}
    for m, w in enumerate(W):
        choices = {held(m, cmds) for cmds in product(ROUTES, repeat=2)}
        points = {(y + w * u, t + w * v)
                  for y, t in points for u, v in choices}
    assert held(0, (1, 1)) == (1, 13)
    assert held(0, (2, 1)) == (2, 13)
    assert min((-y, t) for y, t in points) == (-173, 355)
    assert min(Q(t, y) for y, t in points) == Q(355, 173)
    return [Q(173, 32), Q(355, 32)]


def queue(epochs, c):
    p = 1 - Q(c, epochs)
    mass = {}
    for path in product(range(8), repeat=epochs):
        w = W[path[0]]
        for a, b in zip(path, path[1:]):
            w *= (32 * p.numerator * int(a == b)
                  + (p.denominator - p.numerator) * W[b])
        if w:
            mass[path] = w
    total = sum(mass.values())
    assert total == 32 * (32 * p.denominator) ** (epochs - 1)

    def extreme(sy, st):
        # Each information set has the same past actions and observed queues.
        @cache
        def visit(i, q, installed, paths):
            if i == 3 * epochs:
                recovered = q.bit_count() * sum(mass[path] for path in paths)
                return recovered, recovered
            options = []
            for action in ROUTES:
                groups = {}
                y = t = 0
                for path in paths:
                    left, dy, dt = slot(q, installed, action, path[i // 3])
                    y += mass[path] * dy
                    t += mass[path] * dt
                    groups.setdefault(left, []).append(path)
                for left, group in groups.items():
                    u, v = visit(i + 1, left, action, tuple(group))
                    y += u
                    t += v
                options.append((y, t))
            return min(options, key=lambda z: (sy*z[0] + st*z[1], -z[0], z[1]))

        return visit(0, 0, 1, tuple(mass))

    def edges(lo, hi):
        a, b = lo
        u, v = hi
        mid = extreme(b - v, u - a)
        if mid == hi:
            return [lo, hi]
        assert a < mid[0] < u
        return edges(lo, mid)[:-1] + edges(mid, hi)

    vertices = edges((0, 0), extreme(-1, 0))
    return [(Q(y, total), Q(t, total)) for y, t in vertices]


def compare(h, vertices):
    tests = {}
    for rho in FLOORS:
        goal = h * rho
        tests[str(rho)] = None
        for (a, b), (u, v) in zip(vertices, vertices[1:]):
            if a <= goal <= u:
                coin = (goal - a) / (u - a)
                cost = b + coin * (v - b)
                assert cost / goal <= min(t / y for y, t in vertices if y >= goal)
                tests[str(rho)] = dict(right_probability=coin, Y=goal, T=cost,
                                       ratio=cost / goal)
                break
    assert tests["9/10"] is None
    return dict(vertices=vertices, floors=tests)


def main():
    assert [held(0, (1,)), held(1, (1,))] == [(1, 7), (3, 6)]
    assert [held(0, (2,)), held(2, (2,))] == [(1, 5), (2, 4)]
    data = dict(held_frozen=frozen_held(), held_independent_one_epoch=[
        (Q(3, 2), Q(9, 2)), (2, Q(13, 2))])
    expected = [
        (1, 1, 32, [(32, 80), (80, 214)]),
        (2, 0, 32, [(32, 80), (169, 460)]),
        (2, Q(1, 8), 8192, [(8192, 20480), (42991, 117337),
                             (43021, 117457), (43024, 117493)]),
        (2, 1, 1024, [(1024, 2560), (2560, 6848), (5135, 14297),
                       (5165, 14417), (5168, 14453)])]
    for e, c, scale, coords in expected:
        vertices = queue(e, c)
        assert vertices == [(0, 0)] + [(Q(y, scale), Q(t, scale)) for y, t in coords]
        if e == 1 or c == 0:
            witness = [trial(mask, 3 * e) for mask in range(8)]
            assert tuple(sum(Q(w * value, 32) for w, value in zip(W, column))
                         for column in zip(*witness)) == vertices[-1]
        result = compare(3 * e, vertices)
        assert result["floors"]["3/4"]["ratio"] == {
            (1, 1): Q(575, 216), (2, 0): Q(1115, 411),
            (2, Q(1, 8)): Q(94666, 34799), (2, 1): Q(513893, 185400)
        }[e, c]
        data[f"queue E={e} c={c}"] = result
    print(json.dumps(data, default=str, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

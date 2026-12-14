"""Independent finite checks of priority selection and one-pass retries."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, permutations, product
import json

SHARP = ((3, 2, 1), ((0, 1, 1), (1, 2, 1)))


def boards():
    # For each ordered pair: omit its arc or choose any effective gap.
    for n, bound in ((2, 4), (3, 2)):
        for cap in combinations_with_replacement(range(bound + 1), n):
            pairs = [(i, j) for i, j in permutations(range(n), 2) if cap[j]]
            for gaps in product(*(range(max(1, cap[i])) for i, _ in pairs)):
                yield cap, tuple((i, j, h) for (i, j), h in zip(pairs, gaps) if h)
    yield SHARP


def change(q, i, dx):
    return q[:i] + (q[i] + dx,) + q[i+1:]


def box(top):
    return product(*(range(z + 1) for z in top))


@cache
def priority(d, possible):
    # 'possible' is a family of multisets established by direct searches.
    n = len(d)
    for w in product(range(4), repeat=n):
        keep = (0,) * n
        for i in sorted(range(n), key=w.__getitem__, reverse=True):
            for _ in range(d[i]):
                more = change(keep, i, 1)
                if more not in possible:
                    break
                keep = more
        def scores(k):
            value = sum(a * b for a, b in zip(k, w))
            levels = tuple(sum(a for a, b in zip(k, w) if b > t) for t in range(4))
            return (sum(k), value) + levels
        maxima = tuple(map(max, zip(*(scores(k) for k in possible))))
        assert scores(keep) == maxima


def check(cap, edges, stats):
    n = len(cap)
    states = tuple(box(cap))
    moves = {q: tuple(change(change(q, i, -1), j, 1) for i, j, h in edges
                      if q[j] < cap[j] and q[i] > q[j] + h) for q in states}
    stable = [q for q in states if not moves[q]]
    zero = (0,) * n
    demands = [d for d in box((4,) * n) if sum(d) <= 4]
    sub = {d: tuple((k, tuple(a-b for a, b in zip(d, k))) for k in box(d))
           for d in demands}

    @cache
    def ends(q, k):
        # Admit exactly k. Any move can precede, follow or separate admissions.
        # A partial history can always finish by strictly energy-lowering moves.
        if k == zero and not moves[q]:
            return frozenset([q])
        out = set()
        for y in moves[q]:
            out.update(ends(y, k))
        for i, a in enumerate(k):
            if a and q[i] < cap[i]:
                out.update(ends(change(q, i, 1), change(k, i, -1)))
        return frozenset(out)

    @cache
    def robust(q, k):
        # Choose the next source, then allow every possible full relaxation.
        if k == zero:
            return True
        return any(a and q[i] < cap[i] and
                   all(robust(y, change(k, i, -1))
                       for y in ends(change(q, i, 1), zero))
                   for i, a in enumerate(k))

    stats["graphs"] += 1
    stats["stable_starts"] += len(stable)
    optimum = {}
    for x in stable:
        for d in demands:
            assert robust(x, d) == bool(ends(x, d))
            feasible = tuple(k for k, _ in sub[d] if ends(x, k))
            optimum[x, d] = max(map(sum, feasible))
            priority(d, feasible)
            stats["priority_instances"] += 4**n

    for x in stable:
        for d in demands:
            opt = optimum[x, d]
            stats["demand_instances"] += 1
            for k, skipped in sub[d]:
                a = sum(k)
                for y in ends(x, k):
                    r = optimum[y, skipped]
                    assert opt <= 2*a + r
                    stats["residual_checks"] += 1
                    stats["needs_retry_term"] += int(opt > 2*a)
                    stats["sharp_with_positive_A_and_r"] += int(a > 0 and r > 0 and opt == 2*a + r)
            # Concrete early refusals. Admit whenever possible, processing
            # every request before any move, then take every final relaxation.
            q = tuple(min(c, z + a) for c, z, a in zip(cap, x, d))
            a = sum(q) - sum(x)
            if a < sum(d) and moves[q]:
                skipped = tuple(z + b - t for z, b, t in zip(x, d, q))
                for y in ends(q, zero):
                    r = optimum[y, skipped]
                    assert opt <= 2*a + r
                    stats["unsettled_batch_refusals"] += 1
                    stats["batch_needs_retry_term"] += int(opt > 2*a)

    if (cap, edges) == SHARP:
        x, d = (2, 1, 0), (1, 2, 0)
        full = (2, 2, 0)
        y = (2, 1, 1)
        assert full in moves[change(x, 0, 1)] and full[1] == cap[1]
        assert ends(full, zero) == {y}
        a, r, opt = sum(y)-sum(x), optimum[y, (0, 2, 0)], optimum[x, d]
        assert (a, r, opt) == (1, 1, 3) and opt == 2*a + r
        q = x
        for i in (1, 1, 0):
            assert q[i] < cap[i]
            q, = ends(change(q, i, 1), zero)
        return dict(capacity=cap, arcs=edges, start=x, demands=d,
                    refusal_state=full, settled=y, A=a, r=r, OPT=opt,
                    optimal_order=[1, 1, 0], optimal_endpoint=q)


def main():
    stats = Counter()
    example = None
    for cap, edges in boards():
        example = check(cap, edges, stats) or example
    assert example and stats["batch_needs_retry_term"]
    print(json.dumps(dict(counts=stats, sharp=example), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

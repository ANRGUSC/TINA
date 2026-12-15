"""Exact finite checks for the correlated fair queue examples."""
import json
from fractions import Fraction as Q
from itertools import combinations


def check(label, got, expected):
    if got != expected:
        raise ValueError(f"{label}: got {got}, expected {expected}")


def powerset(labels):
    return [frozenset(c) for k in range(len(labels) + 1) for c in combinations(labels, k)]


AB = frozenset("AB")
ABC = frozenset("ABC")
EMPTY = frozenset()
SIX = tuple(x for x in powerset(ABC) if 0 < len(x) < 3)


def play(queue, live, b, first, later, capacity):
    """Request all first labels, then choose from first outcomes alone."""
    y = t = 0
    targets = first
    for j in range(b):
        if j == 1:
            targets = later(first - queue)
        sent = targets - queue
        if len(sent) > capacity or not queue <= targets:
            raise ValueError("invalid matching or unaccounted resident")
        tests = queue | sent
        queue = tests - live
        y += len(tests - queue)
        t += len(sent) + len(tests)
    return queue, targets, Q(y, b), Q(t - 2 * y, b)


def pair_epoch(state, live, b, sign):
    queue, first = state

    def extend(outcome):
        return AB if len(first) == 2 or bool(outcome) == (sign == 1) else first

    queue, tested, y, f = play(queue, live, b, first, extend, 2)
    following = tested
    if tested == AB:
        if sign == 1 and not queue:
            following = frozenset("A")
        if sign == -1 and len(queue) == 1:
            following = queue
    return (queue, following), y, f


def pair(b, sign, rho):
    u = (1 + rho) / 2
    w = u if sign == 1 else 2 * u / (1 + u)
    law = {x: (1 + sign * rho * (-1 if len(x) == 1 else 1)) / 4 for x in powerset(AB)}
    # Start each mode with arbitrary compatible residents. Its first test set
    # includes every such resident, so the post-test queue is independent of them.
    y = f = next_mass = 0
    for first, weight in [(frozenset("A"), w), (AB, 1 - w)]:
        for live, prob in law.items():
            after = pair_epoch((EMPTY, first), live, b, sign)[0]
            for prior in powerset(first):
                check("resident", pair_epoch((prior, first), live, b, sign)[0], after)
            same, rate, fail = pair_epoch(after, live, b, sign)
            check("pair copy", same, after)
            next_mass += weight * prob * (len(after[1]) == 1)
            y += weight * prob * rate
            f += weight * prob * fail
    check("stationary", next_mass, w)
    check("pair rate", y, 1 - w / 2 + w * u / 2 - w / (2 * b))
    check("pair failures", f, 1 - w * u / 2)
    check("strict saving", y > f, rho > Q(1, b))
    check("half floor", y >= Q(1, 2), True)
    return y, f


def stopping(d):
    """Fresh mandatory set followed by optimal adaptive single probes."""
    lam = Q(12, 13)

    def gain(live):
        return lam if live else -1

    def best(remaining, masks):
        scores = [Q(0)]
        for label in remaining:
            value = Q(0)
            for bit in (False, True):
                subset = tuple(x for x in masks if (label in x) == bit)
                if subset:
                    value += Q(len(subset), len(masks)) * (
                        gain(bit) - lam / 2 + best(remaining - {label}, subset))
            scores.append(value)
        return max(scores)

    result = Q(0)
    for live in SIX:
        observed = d & live
        compatible = tuple(x for x in SIX if x & d == observed)
        result += sum(gain(i in live) for i in d) + best(ABC - d, compatible)
    return result / 6


def six(b):
    y = f = 0
    for live in SIX:
        def extend(outcome):
            return AB if outcome else ABC

        queue = play(EMPTY, live, b, AB, extend, 2)[0]
        again, _, rate, fail = play(queue, live, b, AB, extend, 2)
        check("third label stays vacant", again, AB - live)
        y += rate / 6
        f += fail / 6
    check("six masks", (y, f), (1 + Q(b - 1, 6 * b), 1))
    return 2 + f / y


def simultaneous(m, b):
    labels = frozenset(range(m))
    k = m * (b - 1)
    for h in range(1, m + 1):
        first = frozenset(range(h))
        y = f = 0
        for live in (EMPTY, labels):
            def extend(outcome):
                return labels if outcome else first

            for old in (EMPTY, first):
                queue = play(old, live, b, first, extend, m)[0]
                check("common-bit residents", queue, first - live)
            _, _, rate, fail = play(queue, live, b, first, extend, m)
            y += rate / 2
            f += fail / 2
        check("active point", (y, f), (Q(k + h, 2 * b), Q(h, 2)))
        check("support", f, max(b * y / (k + 1), b * y - Q(k, 2)))
    return m


def main():
    scores = [Q(0), Q(-1, 26), Q(0), Q(-3, 26)]
    for d in powerset(ABC):
        check(f"stopping at {len(d)}", stopping(d), scores[len(d)])
    result = {"scores": scores, "epochs": {}}
    pairs = points = 0
    for b in (2, 3, 4, 9, 10):
        for sign in (-1, 1):
            for rho in (Q(0), Q(1, 2 * b), Q(1, b), Q(b + 1, 2 * b), Q(1)):
                pair(b, sign, rho)
                pairs += 1
        points += sum(simultaneous(m, b) for m in range(1, 6))
        result["epochs"][b] = {"six_price": six(b), "pair_cutoff": Q(1, b),
                               "common_half_floor": 2 + Q(b, 2 * b - 1)}
    check("six optimum", result["epochs"][2]["six_price"], Q(38, 13))
    result.update(pair_cases=pairs, common_points=points)
    print(json.dumps(result, sort_keys=True, default=str))


if __name__ == "__main__":
    main()

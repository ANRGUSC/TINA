"""Five exact examples. Run with python3 mixed_anchors.py (standard library)."""
from fractions import Fraction as F
from itertools import product
import json

T, P, CAPACITY = 12, 4, 3
# Each consecutive pair is a directed control edge taking one slot.
UP = {"A": "AuvC", "B": "BC", "D": "DC", "E": "EvC"}
DOWN = "Cs"


def age(i, phase):
    d, b = len(UP[i]) - 1, len(DOWN) - 1
    limit = T - b - d
    stamp = limit - (limit - phase) % P
    assert stamp % P == phase and stamp <= limit < stamp + P
    return T - stamp


def wrong(n):
    # One step: keep with probability 1/2, else replace by a fair sign.
    p = F(0)
    for _ in range(n):
        p = p / 2 + F(1, 4)
    assert p == (1 - F(1, 2) ** n) / 2
    return p


def bad(n, report):
    return wrong(n) if report == "G" else 1 - wrong(n)


def pick(routes, costs):
    return min(zip(costs, routes))[1]  # alphabetical ties


def risks(phases):
    ages = [age(i, phi) for i, phi in zip("BE", phases)]
    x, y = map(wrong, ages)
    # Two independent stationary reports, zero entry backlogs, K=16.
    costs = [2 + 16 * min(bad(n, r) for n, r in zip(ages, pair))
             for pair in product("GX", repeat=2)]
    return dict(ages=ages, mean_age=F(sum(ages), 2), mean_wrong=(x + y) / 2,
                any_wrong=1 - (1 - x) * (1 - y), bayes_cost=sum(costs) / 4)


def decision(routes, phases, queue, reports, k=16, fifo=False):
    assert len(routes) == len(phases) == len(queue) == len(reports)
    assert all(0 <= q < CAPACITY for q in queue)
    ages = [age(i, phi) for i, phi in zip(routes, phases)]
    horizons = [a + (q + 1 if fifo else 0) for a, q in zip(ages, queue)]
    plugin = [2 + q + k * (r == "X") for q, r in zip(queue, reports)]
    bayes = [2 + q + k * bad(h, r) for q, h, r in zip(queue, horizons, reports)]
    return dict(routes=routes, ages=ages, horizons=horizons, plugin=plugin,
                expected=bayes, stale=pick(routes, plugin), local=pick(routes, queue),
                bayes=pick(routes, bayes))


def shared():
    # A and B now measure the same chain. Its newer state screens off the older.
    naive = decision("AB", [3, 2], [1, 0], "GX")
    older, newer = naive["ages"]
    evidence = F(1, 2) * wrong(older - newer)
    joint_bad = evidence * bad(newer, "X")
    posterior = joint_bad / evidence
    scores = [2 + q + 16 * posterior for q in [1, 0]]
    return dict(evidence=evidence, posterior_bad=posterior,
                naive_expected=naive["expected"], naive=naive["bayes"],
                expected=scores, bayes=pick("AB", scores))


def main():
    pairs = [risks(p) for p in [(2, 0), (1, 1), (2, 3), (1, 0)]]
    assert [r["mean_wrong"] for r in pairs] == [F(27, 64), F(7, 16), F(55, 128), F(29, 64)]
    assert [r["any_wrong"] for r in pairs] == [F(171, 256), F(175, 256), F(347, 512), F(359, 512)]
    assert [r["bayes_cost"] for r in pairs] == [9, F(19, 2)] * 2

    base = ("ABD", [3, 2, 2], [1, 2, 0], "GGX")
    snap = decision(*base)
    assert snap["expected"] == [F(43, 4), 10, 12]
    assert [snap[p] for p in ("stale", "bayes", "local")] == list("ABD")

    equal = decision("BE", [1, 1], [0, 0], "GX")
    assert equal["expected"] == [9, 11] and equal["stale"] == equal["bayes"] == "B"

    common = shared()
    assert common["evidence"] == F(7, 32) and common["expected"] == [13, 12]
    assert (common["naive"], common["bayes"]) == ("A", "B")

    fifo = {str(k): decision(*base, k=k, fifo=True) for k in (16, 128)}
    assert fifo["16"]["expected"] == [F(175, 16), F(47, 4), 11]
    assert fifo["128"]["expected"] == [F(133, 2), 66, 74]
    assert [fifo[k]["bayes"] for k in ("16", "128")] == ["A", "B"]
    result = dict(equal_means=pairs, snapshot=snap, equal_age=equal,
                  shared_chain=common, fifo=fifo)
    print(json.dumps(result, default=str, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

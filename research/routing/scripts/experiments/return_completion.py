"""Exact two-round test of extending a set of compulsory observations."""
from fractions import Fraction as Q
import json


def bits(name):
    return sum(1 << (ord(label) - ord("A")) for label in name)


def labels(mask):
    return "".join(chr(ord("A") + i) for i in range(mask.bit_length()) if mask >> i & 1)


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            return
        part = (part - 1) & mask


def main():
    graph = ["AB", "CD", "ACE", "FG", "HI", "FHJ", "EJ"]
    t = bits("ACEFHJ")
    d = 10
    full = (1 << d) - 1
    unit = 1 << (2 * d)
    menu = {0}
    for neighborhood in graph:
        menu |= {old | bits(i) for old in menu for i in neighborhood if not old & bits(i)}
    choices = [[a for a in subsets(mask) if a in menu] for mask in range(full + 1)]
    rank = [max(a.bit_count() for a in acts) for acts in choices]
    assert rank[t] == 6 and rank[full] == 7
    order = sorted(range(full + 1), key=int.bit_count, reverse=True)
    state_count = hold_count = probe_count = 0
    before = [0] * (full + 1)
    for step in (1, 2):
        values = {}
        after = [0] * (full + 1)
        for marked in order:
            for f in subsets(marked):
                live = marked ^ f
                state_count += 1
                # At b=lambda=2 the best second slot always takes a live basis.
                best = max((unit * (op.bit_count() + rank[live] - f.bit_count())
                            + before[f | op]) for op in choices[live])
                hold_count += len(choices[live])
                # Opening at full rank is optimal, so hidden and flagged holds agree.
                assert any(unit * (2 * rank[live] - f.bit_count()) + before[f | op] == best
                           for op in choices[live] if op.bit_count() == rank[live])
                rest = full ^ marked
                while rest:
                    i = rest & -rest
                    rest ^= i
                    pair = values[f | i, live] + values[f, live | i]
                    assert pair % 2 == 0
                    best = max(best, pair // 2)
                    probe_count += 1
                values[f, live] = best
                after[marked] += best
            after[marked], rem = divmod(after[marked], 1 << marked.bit_count())
            assert rem == 0
        if step == 1:
            assert after[0] == after[t]
            for mask in order:
                nullity = sum(a.bit_count() - rank[a] for a in subsets(mask))
                assert after[0] - after[mask] == (unit >> mask.bit_count()) * nullity
        before = after
    assert before[0] == before[t]
    losses, exceptions = {}, {}
    for label in labels(full ^ t):
        i = bits(label)
        assert rank[t | i] == rank[t] + 1
        loss = Q(before[t] - before[t | i], unit)
        assert loss == Q(3, 8192)
        losses[label] = str(loss)
        for f in subsets(t):
            live = t ^ f
            slack = Q(2 * values[f, live] - values[f | i, live] - values[f, live | i], 2 * unit)
            if slack:
                assert slack == Q(3, 128) and label not in exceptions
                exceptions[label] = labels(f)
    assert exceptions == {"B": "C", "D": "A", "G": "H", "I": "F"}
    print(json.dumps({
        "sources": graph, "tested": labels(t), "rank": rank[t], "full_rank": rank[full],
        "success": "1/2", "slots": 2, "slope": 2, "rounds": 2,
        "states": state_count, "opening_rows": hold_count, "probe_rows": probe_count,
        "empty_value": str(Q(before[0], unit)),
        "tested_mean": str(Q(before[t], unit)), "extension_losses": losses,
        "failed_set_at_unique_loss": exceptions, "conditional_loss": "3/128",
    }, indent=2))


if __name__ == "__main__":
    main()

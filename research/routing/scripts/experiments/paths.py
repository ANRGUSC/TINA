"""FIFO packet replay of the line family. Python 3, standard library, JSON stdout."""
import json
from collections import Counter, deque
from fractions import Fraction


class Line:
    def __init__(self, length, rule):
        assert rule in ("pressure", "eager", "guard", "nack")
        self.q = [deque() for _ in range(length)]
        self.rule = rule
        self.history = []  # ID = index, never recycled

    def residents(self):
        return [p for queue in reversed(self.q) for p in queue]

    def period(self, offers, recovery=None, reverse=True):
        """Fixed serial opportunities. State and IDs survive period boundaries."""
        if recovery is None:
            recovery = offers
        q, hist, rule = self.q, self.history, self.rule
        L, cap = len(q), 2 * len(q)
        pressure = rule == "pressure"
        old, first = self.residents(), len(hist)
        offset = {p: len(hist[p]) for p in old}
        sent, delivered = [0] * L, []
        for live, frames in ((False, offers), (True, recovery)):
            edges = range(L - 1, -1, -1) if live and reverse else range(L)
            for _ in range(frames):
                if not live:
                    if len(q[0]) == cap:
                        hist.append("S")
                    else:
                        q[0].append(len(hist))
                        hist.append("A")
                for i in edges:
                    src = q[i]
                    if not src:
                        continue
                    p = src[0]
                    if i == L - 1:
                        if pressure and len(src) <= 1:
                            continue
                        sent[i] += 1
                        if live:
                            hist[p] += "Y"
                            delivered.append(src.popleft())
                        else:
                            hist[p] += "F"  # failed exit, head stays
                        continue
                    dst = q[i + 1]
                    if pressure and len(src) <= len(dst) + 1:
                        continue
                    full = len(dst) == cap
                    if full and rule == "guard":
                        continue
                    sent[i] += 1
                    if full:
                        if rule == "nack":
                            hist[p] += "N"  # retry charged, head stays
                        else:
                            assert rule == "eager"
                            src.popleft()   # ACK, then receiver discards
                            hist[p] += "D"
                            assert i == L - 2
                    else:
                        dst.append(src.popleft())
                        hist[p] += "M"
                if pressure and (not live or reverse):
                    # Test that one scheduled pass has relaxed every internal edge.
                    assert all(len(q[i]) <= len(q[i+1]) + 1 for i in range(L-1))
            if not live:
                self.peak = tuple(map(len, q))
        self.end = tuple(map(len, q))

        # Audit individual paths, including work on IDs still outstanding.
        ids = old + list(range(first, len(hist)))
        remaining = self.residents()
        assert [p for p in ids if hist[p][-1] not in "SD"] == delivered + remaining
        assert all(hist[p].count("M") == i for i, queue in enumerate(q) for p in queue)
        assert all(hist[p].count("M") == L - 1 for p in delivered)
        assert all(hist[p].count("M") == L - 2 for p in ids if hist[p][-1] == "D")
        count = Counter("".join(hist[p][offset.get(p, 0):] for p in ids))
        assert count["A"] + count["S"] == offers and count["Y"] == len(delivered)
        assert sum(sent) == sum(count[c] for c in "MDFNY")
        assert sent[-1] == count["F"] + count["Y"] and max(sent) <= offers + recovery
        assert count["F"] <= offers and count["Y"] <= recovery
        self.sent = sent
        self.delivered = delivered
        return dict(Y=len(delivered), new_Y=sum(p >= first for p in delivered),
                    T=sum(sent), cost=str(Fraction(sum(sent), len(delivered))),
                    failed_exit=count["F"], nack=count["N"],
                    source_loss=count["S"], relay_loss=count["D"],
                    remaining=len(remaining))


def check(length):
    L = length
    n, k = L * L, 2 * L
    B = tuple(range(L, 0, -1))
    E = tuple(x + L for x in B)
    b = sum(B)
    assert sum(E) == n + b
    row = dict(L=L, warm={}, short={})
    for rule in ("pressure", "eager", "guard", "nack"):
        path = Line(L, rule)
        prime = path.period(n + b)
        if rule == "pressure":
            assert path.peak == E and path.end == B
            assert prime["Y"] == prime["failed_exit"] == n
            assert path.residents() == list(range(n, n + b))
        else:
            assert not any(path.end)
        for repeat in range(2):
            old, first = path.residents(), len(path.history)
            r = path.period(n)
            if repeat:
                assert r == row["warm"][rule]
            row["warm"][rule] = r
            assert r["failed_exit"] == n and not r["source_loss"]
            assert r["relay_loss"] == (n - k if rule == "eager" else 0)
            assert r["Y"] == (k if rule == "eager" else n)
            assert r["nack"] == (sum(t // k for t in range(n)) if rule == "nack" else 0)
            assert r["T"] == L*n + r["Y"] + r["nack"]
            if rule == "pressure":
                assert path.peak == E and path.end == B
                assert path.sent == [n] * (L - 1) + [2*n]
                assert path.delivered == old + list(range(first, first + n - b))
                assert path.residents() == list(range(first + n - b, first + n))
            else:
                assert path.delivered == list(range(first, first + r["Y"]))
                assert not any(path.end)
                if rule == "eager":
                    assert path.peak == (0,) * (L - 1) + (k,)
        if L == 2:
            row.setdefault("histories", {})[rule] = path.history.copy()
        if rule == "nack":
            continue
        # No sweep reversal on recovery. Test the same metrics under fixed order.
        forward = path.period(n, reverse=False)
        assert forward == r
        assert path.end == (B if rule == "pressure" else (0,) * L)

        if rule == "guard":
            continue
        # Cut the common recovery window to k exit chances, then repeat.
        partial = path.period(n, recovery=k)
        assert partial["Y"] == k
        short = path.period(n, recovery=k)
        assert short["Y"] == k and short["failed_exit"] == n
        assert short["source_loss"] == (n - k if rule == "pressure" else 0)
        assert short["relay_loss"] == (n - k if rule == "eager" else 0)
        assert short["T"] == (L*k + n if rule == "pressure" else L*n + k)
        row["short"][rule] = short

    cold_path = Line(L, "pressure")
    cold = cold_path.period(n)
    assert cold_path.end == B and cold["Y"] == cold["failed_exit"] == n - b
    assert cold["T"] == (L + 1)*(n - b) + sum(i*x for i, x in enumerate(B))
    assert cold["cost"] == str(Fraction(4*(L + 1), 3))
    row["cold_pressure"] = cold
    return row


def main():
    if not __debug__:
        raise RuntimeError("Run Python without -O so the replay checks execute")
    rows = [check(L) for L in range(2, 33)]
    print(json.dumps(dict(
        tested_lengths=len(rows), warm_repeats=2,
        schedule="Each frame visits every edge once, forward on outage, reverse on recovery",
        forward_only_checked=["pressure", "eager", "guard"],
        short="Second consecutive recovery limited to 2L frames",
        histories="L=2 IDs in order through priming and two repeats",
        codes=dict(A="accepted", S="source loss", M="move", D="post-ACK loss",
                   N="full NACK", F="exit failed", Y="delivered"),
        rows=rows), sort_keys=True))


if __name__ == "__main__":
    main()

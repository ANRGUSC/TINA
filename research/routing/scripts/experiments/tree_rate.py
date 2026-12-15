"""Exact checks for parallel routes with delayed, selected service feedback.

Run with Python 3. No pretraffic data in the finite decision trees. All values
except the integer counts use rational arithmetic.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import comb, isqrt


def optimum(law, rate, delay, reports, length):
    """Max expected total. Filter whole hidden windows, branch on observations."""
    d = max(1, max(law).bit_length())
    keep = max(1, delay - 1, (reports or 1) - 1)
    assert sum(law.values()) == 1 and (reports is None or reports > 1)

    @lru_cache(None)
    def solve(left, belief, pending):
        # Each path stores the last 'keep' masks, up to the preceding epoch.
        expanded = []
        for path, mass in belief:
            for x, weight in law.items():
                prob = (rate * weight + (1 - rate) * (x == path[-1])
                        if path else weight)
                expanded.append((path + (x,), mass * prob))
        best = F(-1)
        for arm in range(d):
            actions = pending + (arm,)
            groups = defaultdict(lambda: defaultdict(F))
            gain = F()
            for path, mass in expanded:
                gain += mass * ((path[-1] >> arm) & 1)
                if left == 1:
                    continue
                receipt = ((path[-delay] >> actions[-delay]) & 1
                           if len(path) >= delay else None)
                report = (path[-reports] if reports and len(path) >= reports
                          else None)
                groups[receipt, report][path[-keep:]] += mass
            for branch in groups.values():
                weight = sum(branch.values())
                posterior = tuple(sorted((p, v / weight)
                                         for p, v in branch.items()))
                gain += weight * solve(left - 1, posterior,
                                       actions[1 - delay:] if delay > 1 else ())
            best = max(best, gain)
        return best

    return solve(length, (((), F(1)),), ())


def one_live(d):
    return {1 << i: F(1, d) for i in range(d)}


def independent(d, p):
    return {x: p ** x.bit_count() * (1 - p) ** (d - x.bit_count())
            for x in range(1 << d)}


def exchangeable(law, rate, reports, length):
    """Cumulative formula, delay one, with an initial draw in lieu of a reset."""
    d = max(law).bit_length()
    q = 1 - rate
    p = sum(w for x, w in law.items() if x & 1)
    full = p + q * (1 - law.get(0, 0) - p)
    miss = []
    for j in range(length):
        miss.append(sum(w * F(comb(max(d - j - 2, 0), x.bit_count()),
                              comb(d, x.bit_count()))
                        for x, w in law.items() if x))
    result = p
    for s in range(1, length):
        # The report available at decision s+1 is dated s+1-reports.
        old = reports is not None and s >= reports
        k = reports - 1 if old else s - 1
        gap = sum(rate * q**j * miss[j] for j in range(k))
        if not old:
            gap += q**k * miss[k]
        result += full - q * gap
    return result


def check_trees():
    cases = 0
    for law in [one_live(d) for d in range(2, 6)] + [
            independent(3, F(1, 3)), independent(3, F(1, 2))]:
        d = max(law).bit_length()
        for rate, reports in product((F(1, 4), F(1, 2)), (None, 2, 3)):
            length = min(5, d + 1)
            assert optimum(law, rate, 1, reports, length) == exchangeable(
                law, rate, reports, length)
            cases += 1
    for law in (one_live(2), independent(2, F(1, 3))):
        p = sum(w for x, w in law.items() if x & 1)
        for a in (2, 3, 4):
            full = p + F(1, 2)**a * (1 - law.get(0, 0) - p)
            assert optimum(law, F(1, 2), a, None, a + 3) == a * p + 3 * full
            cases += 1
    # Marginal value past startup computed by unrestricted finite optimization.
    witness = {}
    for reports in (None, 2):
        vals = [optimum(one_live(4), F(1, 2), 1, reports, t) for t in (4, 5)]
        witness['receipts_only' if not reports else 'combined'] = vals[1] - vals[0]
    witness.update(reports_age_two=F(1, 4) + F(3, 4) * F(1, 2)**2,
                   reports_age_one=F(1, 4) + F(3, 4) * F(1, 2))
    assert witness == dict(receipts_only=F(15, 32), combined=F(1, 2),
                           reports_age_two=F(7, 16), reports_age_one=F(5, 8))
    return cases + 4, witness


def check_recovery():
    """Try even inconsistent initial pipelines. By rotation start the scan at 0."""
    cases = 0
    for d, a in product((3, 4), range(1, 5)):
        prior = [(-a, 0)] + list(product(range(1 - a, 0), range(d)))
        bound = 2 * a + d - 2
        for mask, first, (last, good) in product(
                range(1, 1 << d), product(range(d), repeat=a), prior):
            arms = list(first)
            scan = 0
            for s in range(bound + 2 * a + 1):
                if mask >> arms[s] & 1:
                    last, good = s, arms[s]
                if s - last < a:
                    arms.append(good)
                else:
                    arms.append(scan)
                    scan = (scan + 1) % d
                assert s < bound or mask >> arms[-1] & 1
            cases += 1
    return cases


def check_rates():
    cases = 0
    for d, a, r in product((3, 4, 8, 16, 32), (1, 2, 8, 32, 128),
                           (F(1, 1024), F(1, 64), F(1, 5), F(3, 4))):
        q = 1 - r
        v = d / r
        root = isqrt(v.numerator // v.denominator)
        m = min(a, root)
        period = root + (root**2 < v)
        order_sq = min(1, (r * (d + a))**2, d * r)
        upper = min(1, 1 - q**(2 * a + d - 2), F(d, period) + r * (period - 1))
        assert upper**2 <= 4 * order_sq
        for beta in (F(1), F(d - 1, d)**(d - 1)):
            search = beta / d * sum(r * q**j * (d - 2 - j) for j in range(d - 2))
            stale = (beta**2 * (d - 2) * sum(r * q**(2 * j) for j in range(m))
                     / (d + beta * sum((j + 1) * r * q**j for j in range(m))))
            assert ((48 * max(search, stale) / beta**2)**2 >= order_sq)
            assert max(search, stale) <= upper
            cases += 1
    return cases


def check_safe():
    rows = []
    cases = 0
    for scale in (2, 4, 8, 16, 32):
        r = F(1, scale**2)
        q = 1 - r
        n = 1
        while q**(n - 1) * (1 + r * (n + 1)) > 1:
            n += 1
        s = (1 - q**n) / r
        c = (n + 2 - s) / (n + s)
        low = high = F()
        for length in range(1, 3 * n + 1):
            p = (1 - q**length) / 2
            low += 1 - p
            high += p
            cost_low = high + q**length
            cost_high = low - q**length
            assert cost_low - c * low >= -(1 - c) * p
            assert cost_high - c * high >= (1 - c) * p
            if length == n:
                assert cost_low - c * low == -(1 - c) * p
                # Balance low-to-high and high-to-low transitions at probes.
                live_gap = (r / 2 * cost_low + p * r / 2) / (r / 2 * n + p)
                assert live_gap == c / 2
            cases += 1
        rows.append(dict(r=r, wait=n, gap_over_sqrt_r_millionths=
                         (10**6 * scale * (c - r)) // 2))
    return cases, rows


if __name__ == '__main__':
    trees, refutation = check_trees()
    segments, safe = check_safe()
    print(json.dumps(dict(decision_trees=trees, clipping=refutation,
                          recovery=check_recovery(), rates=check_rates(),
                          segments=segments, safe=safe), default=str,
                     sort_keys=True, indent=2))

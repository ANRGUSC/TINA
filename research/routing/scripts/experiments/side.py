"""Exact replay of the one-spare policies with fair always-tested side lanes."""
from fractions import Fraction as F
from math import comb
import json


def stationary(matrix):
    """Solve pi P = pi, sum pi = 1, by exact elimination."""
    size = len(matrix)
    rows = [[matrix[j][i] - int(i == j) for j in range(size)] + [F(0)]
            for i in range(size - 1)] + [[F(1)] * (size + 1)]
    for col in range(size):
        pivot = next(i for i in range(col, size) if rows[i][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        den = rows[col][col]
        rows[col] = [x / den for x in rows[col]]
        for i in range(size):
            if i != col and rows[i][col]:
                fac = rows[i][col]
                rows[i] = [a - fac * b for a, b in zip(rows[i], rows[col])]
    dist = [row[-1] for row in rows]
    assert all(p >= 0 for p in dist) and sum(dist) == 1
    assert [sum(x * p for x, p in zip(col, dist)) for col in zip(*matrix)] == dist
    return dist


def replay(m, eta, k):
    """Enumerate ordered masks on each draw. k=None is full search."""
    d = m + 1
    states = [(n, h) for n in (m, d) for h in range(n + 1)]
    ids = {state: i for i, state in enumerate(states)}
    P, rates = [], []
    mass = F(1, 1 << d)
    for n, h in states:
        # Canonical ordering puts old failures first. Slot one tests the first
        # m labels unless every label is forced, or full search starts with h>0.
        row = [F(0)] * len(states)
        rate = [F(0)] * d
        for failures in range(1 << d):
            prefix = failures & ((1 << m) - 1)
            i = prefix.bit_count()
            if k is None:
                extra = F(h > 0 or i > 0)
            elif h == d or 1 <= i <= k:
                extra = F(1)
            elif n == d and 1 <= h <= m and prefix == (1 << h) - 1:
                # The old omitted live lane must be used if no change was seen.
                extra = eta
            else:
                extra = F(0)
            row[ids[d, failures.bit_count()]] += mass * extra
            row[ids[m, i]] += mass * (1 - extra)
            rate[i] += mass * extra
        assert sum(row) == 1
        P.append(row)
        rates.append(rate)
    pi = stationary(P)
    weighted = list(zip(states, pi))
    t = [sum(x * p for x, p in zip(col, pi)) * (1 << m) / comb(m, i)
         for i, col in enumerate(zip(*rates))]
    phi = sum(p * h for (n, h), p in weighted)
    service = sum(p * min(n - h, m) for (n, h), p in weighted)
    waits = sum(p for (n, h), p in weighted if n == d and 1 <= h <= m)
    v = sum(p for (n, h), p in weighted if n == d)
    assert phi == (m + v) / 2
    return t, v, phi, service, waits if k is not None else F(0)


def curve(m, eta, b):
    """Build the closed-form vertices, separately from the transition replay."""
    d = m + 1
    p = [F(comb(m, i), 1 << m) for i in range(d)]
    g = F(1, 1 << d)
    K = (b - 1) * g - 1
    R = {m: 1 / g}
    if eta:
        for i in range(m, 1, -1):
            a = p[i] / (2 * comb(m, i))
            nu = p[i - 1] / (2 * comb(m, i))
            R[i - 1] = ((1 - eta * a) * R[i] - 1) / (eta * nu)
            assert R[i - 1] > R[i]
    out = [(F(m, 2), F(m, 2))]
    for k in (range(1, m + 1) if eta else (m - 1, m)):
        tau = 1 / R[k] if k in R else F(0)
        predicted = [tau] + [F(1) if i <= k else R[i] * tau
                             for i in range(1, m + 1)]
        t, v, phi, service, waits = replay(m, eta, k)
        assert t == predicted and v == sum(x * y for x, y in zip(t, p))
        assert v + K * tau == b * ((m + v) / 2 - service) + waits
        point = (service - waits / b, phi)
        if point != out[-1]:
            out.append(point)
    t, v, phi, service, waits = replay(m, eta, None)
    assert t == [(1 - p[0]) / (1 - p[0] / 2)] + [F(1)] * m
    assert service == F(d, 2) - g and v == t[0] * (1 + g)
    out.append((service, phi))
    base = out[0]
    full = out[-1]
    chord = (full[1] - base[1]) / (full[0] - base[0])
    if K <= 0:
        assert all(f - base[1] >= chord * (y - base[0]) for y, f in out)
    else:
        assert all(x[0] < y[0] for x, y in zip(out, out[1:]))
        slopes = [(y[1] - x[1]) / (y[0] - x[0]) for x, y in zip(out, out[1:])]
        assert all(x < y for x, y in zip(slopes, slopes[1:]))
        assert slopes[0] < chord
    return out


def main():
    cases = 0
    for m in range(1, 6):
        threshold = 1 + (1 << (m + 1))
        for eta in (F(1), F(1, 2), F(1, 4), F(1, 8), F(0)):
            for b in (2, threshold - 1, threshold, threshold + 1, 3 * threshold):
                curve(m, eta, b)
                cases += 1
    price = F(63, 50)
    examples = {}
    expected = [F(67, 256), F(54469, 208000), F(131, 500)]
    for eta, bound in zip((F(1), F(1, 2), F(0)), expected):
        vals = curve(2, eta, 10)
        value, y, phi = max((price * y - phi, y, phi) for y, phi in vals)
        assert value == bound
        examples[str(eta)] = dict(y=str(y), phi=str(phi), support=str(value))
    gap = expected[1] - expected[0]
    assert gap == F(63, 416000)
    print(json.dumps(dict(cases=cases, examples_by_silence=examples,
                          shared_clock_gain=str(gap)), sort_keys=True))


if __name__ == '__main__':
    main()

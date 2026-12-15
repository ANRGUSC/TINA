"""Replay frontier policies with labelled queues and independent rational accounting."""
from fractions import Fraction as F
from functools import lru_cache
import json

from spare_frontier import curve


def first(bits, count):
    """Choose empty labels in a fixed order."""
    chosen = 0
    while count > 0 and bits:
        bit = bits & -bits
        bits ^= bit
        chosen |= bit
        count -= 1
    return chosen


def action(m, aux, rule, prior, slot, full, seen):
    """Queue controller. Only post-slot queues and tested labels enter memory."""
    circuit = (1 << (m+1))-1
    old_full, old_seen = prior
    live_aux = aux & ~full
    empty = circuit & ~full
    if rule == 'fixed':
        return live_aux | (empty & ((1 << m)-1))

    if rule == 'search' or slot == 0:
        # Residents test automatically. Only the trigger schedules wait for them.
        limit = m if rule == 'search' else max(0, m-(full & circuit).bit_count())
        preferred = old_seen if slot == 0 else seen
        send = first(empty & preferred, limit)
        send |= first(empty & ~preferred, limit-send.bit_count())
    else:
        send = first(empty & seen, m)
        if slot == 1 and seen != circuit:
            failures = (full & circuit).bit_count()
            trigger = 1 <= failures <= rule[live_aux.bit_count()]
            repeat = old_seen == circuit and (old_full & circuit) and full == old_full
            if trigger or repeat:
                assert failures > 0 and (circuit ^ seen).bit_count() == 1
                send |= circuit ^ seen
    return live_aux | send


def epoch(m, aux, rule, b, prior, mask):
    """The physical exits use the mask only after each command has been chosen."""
    circuit = (1 << (m+1))-1
    full, _ = prior
    seen = deliveries = attempts = 0
    for slot in range(b):
        send = action(m, aux, rule, prior, slot, full, seen)
        assert not send & full and (send & circuit).bit_count() <= m
        attempted = full | send
        seen |= attempted & circuit
        deliveries += (attempted & mask).bit_count()
        attempts += send.bit_count() + attempted.bit_count()
        full = attempted & ~mask
        assert (full & aux) == aux & ~mask
    assert seen.bit_count() >= m
    return (full, seen), deliveries, attempts


def mean_rewards(rows, total):
    """Solve two Poisson equations jointly using fraction-free elimination."""
    # Identical labelled transition rows and rewards imply identical biases.
    # Compress only after enumeration and recheck the original equations below.
    ids, classes, unique = {}, [], []
    for weights, y, t in rows:
        key = (tuple(sorted(weights.items())), y, t)
        if key not in ids:
            ids[key] = len(unique)
            unique.append((weights, y, t))
        classes.append(ids[key])
    n = len(unique)
    # Unknowns: mean per epoch, then the biases at states 1,...,n-1.
    a = []
    for i, (weights, y, t) in enumerate(unique):
        row = [0]*n
        row[i] = total
        for j, w in weights.items():
            row[classes[j]] -= w
        row[0] = total
        a.append(row+[y, t])
    last = 1
    for k in range(n-1):
        if not a[k][k]:
            pivot = next(i for i in range(k+1, n) if a[i][k])
            a[k], a[pivot] = a[pivot], a[k]
        row = a[k]
        for i in range(k+1, n):
            other = a[i]
            factor = other[k]
            for j in range(k+1, n+2):
                other[j] = (other[j]*row[k]-factor*row[j])//last
        last = row[k]
    values = []
    for col in (0, 1):
        sol = [F(0)]*n
        for i in reversed(range(n)):
            rest = sum(a[i][j]*sol[j] for j in range(i+1, n) if a[i][j])
            sol[i] = (F(a[i][n+col])-rest)/a[i][i]
        avg, sol[0] = sol[0], F(0)
        bias = [sol[j] for j in classes]
        for i, row in enumerate(rows):
            assert total*(avg+bias[i]) == row[1+col] + sum(
                w*bias[j] for j, w in row[0].items())
        values.append(avg)
    return tuple(values)


def replay(m, s, b, f, rule):
    """Weight each concrete mask. No lumping by live count or alarm likelihood."""
    labels = m+1+f
    aux = ((1 << f)-1) << (m+1)
    a, c = s.numerator, s.denominator-s.numerator
    total = s.denominator**labels
    masks = [(z, a**z.bit_count()*c**(labels-z.bit_count())) for z in range(1 << labels)]
    assert sum(w for _, w in masks) == total

    @lru_cache(None)
    def run(state, z):
        return epoch(m, aux, rule, b, state, z)

    initial = (0, (1 << m)-1)
    states = [initial]
    index = {initial: 0}
    rows = []
    # Include the immediate state too, so consecutive redraws cannot escape.
    for state in states:
        weights, y, t = {}, 0, 0
        for z, weight in masks:
            immediate, _, _ = run(state, z)
            settled, dy, dt = run(immediate, z)
            assert run(settled, z) == (settled, dy, dt)
            for new in (immediate, settled):
                if new not in index:
                    index[new] = len(states)
                    states.append(new)
            j = index[settled]
            weights[j] = weights.get(j, 0)+weight
            y += weight*dy
            t += weight*dt
        rows.append((weights, y, t))
    avg_y, avg_t = mean_rewards(rows, total)
    run.cache_clear()
    return avg_y/b, avg_t/b, len(states), len(states)*len(masks)


def check():
    cases = [(2, F(1, 2), b, 0) for b in (2, 3, 9, 10)]
    cases += [(m, F(s), b, f) for m, s, b in
              ((1, '2/3', 5), (2, '1/3', 29), (2, '1/2', 10),
               (2, '2/3', 8), (3, '2/3', 7)) for f in (1, 2)]
    cases += [(3, F(1, 2), 18, 0)]
    schedules = states = branches = adaptive = 0
    sample = []
    for m, s, b, f in cases:
        for point in curve(m, s, b, f):
            rule = point['schedule']
            y, t, n, tests = replay(m, s, b, f, rule)
            assert (y, t, t/y) == (point['y'], point['t'], point['price']), (
                m, s, b, f, rule, y, t, point)
            states += n
            branches += tests
            schedules += 1
            if isinstance(rule, tuple) and len(set(rule)) > 1:
                adaptive += 1
                if (m, s, b, f) == (2, F(2, 3), 8, 2):
                    sample.append(dict(cut=rule, y=y, t=t))
    assert len(sample) == 2
    return dict(status='pass', cases=len(cases), schedules=schedules, adaptive=adaptive,
                labelled_states=states, state_mask_pairs=branches, biased_examples=sample)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print(json.dumps(check(), default=str, indent=2, sort_keys=True))

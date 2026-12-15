"""Exact support and packet replay for two K_{2,3} groups with a common clock."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json
from math import comb, prod

PRICE = Q(63, 50)
SLOTS = 10
ALL = tuple((n, k) for n in range(4) for k in range(n + 1))
SETTLED = ((2, 0), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3))
PAIR, THREE = 3, 7  # Label masks 011 and 111.


def solve(rows):
    """Exact elimination with two right sides, admissions and failures."""
    count = len(rows)
    for i in range(count):
        j = next(j for j in range(i, count) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [a / rows[i][i] for a in rows[i]]
        for j, row in enumerate(rows):
            if j != i and row[i]:
                rows[j] = [a - row[i]*b for a, b in zip(row, rows[i])]
    return [tuple(row[count:]) for row in rows]


def copy_rates(s):
    y = sum(min(n-k, 2) - Q(n == 3 and k in (1, 2), SLOTS) for n, k in s)
    return y, Q(sum(k for n, k in s))


def kernel(s, mode):
    """Construct the fresh transition by enumerating jointly labelled outcomes."""
    opening = tuple(THREE if k == 3 else PAIR for n, k in s)
    old = tuple((1 << k)-1 for n, k in s)
    out = Counter()
    for down in product(range(8), repeat=len(s)):
        mid = tuple(d & t for d, t in zip(down, opening))
        mask = PAIR if mode == 'two' else THREE
        same = all((x ^ y) & mask == 0 for x, y in zip(old, mid))
        after = []
        for a, t, m, d in zip(s, opening, mid, down):
            add = m.bit_count() == 1 or (a == (3, 2) and same and mode != 'flag')
            if t == THREE or add:
                after.append((3, d.bit_count()))
            else:
                after.append((2, m.bit_count()))
        out[tuple(after)] += 1
    return {u: Q(c, 8**len(s)) for u, c in out.items()}


def policy(mode):
    dim = 1 if mode == 'solo' else 2
    states = tuple(product(SETTLED, repeat=dim))
    pos = {s: i for i, s in enumerate(states)}
    transition = {s: kernel(s, mode) for s in states}
    rows = []
    for s in states:
        row = [Q(0)]*(len(states)+3)
        row[pos[s]] += 1
        for u, p in transition[s].items():
            row[pos[u]] -= p
        row[-3:] = [Q(1), *copy_rates(s)]
        rows.append(row)
    # The initial pair is fixed on each side. Give its fresh law mean bias zero.
    row = [Q(0)]*(len(states)+3)
    for u, p in transition[((2, 0),)*dim].items():
        row[pos[u]] += p
    rows.append(row)
    answer = solve(rows)
    y, f = answer[-1]
    gain = PRICE*y-f

    @cache
    def value(s):
        if s in pos:
            v, w = answer[pos[s]]
            return PRICE*v-w
        i = next(i for i, a in enumerate(s) if a not in SETTLED)
        n, k = s[i]
        return sum(value(s[:i] + ((n+1, k+j),) + s[i+1:]) for j in range(2))/2

    for s in states:
        cy, cf = copy_rates(s)
        assert gain+value(s) == PRICE*cy-cf+sum(p*value(u) for u, p in transition[s].items())
    return dim, y, f, gain, value, transition


def epoch(start, down, mode, fresh):
    """Run the actual queue rule. Only flagged mode sees whether a draw occurred."""
    opening = []
    for memory, residents in start:
        tested = memory
        if memory == THREE and residents != THREE:
            # Omit the largest remembered vacancy.
            tested ^= 1 << ((memory ^ residents).bit_length()-1)
        opening.append(tested)
    first = [o & d for o, d in zip(opening, down)]
    same = not (mode == 'flag' and fresh)
    for o, m, (_, old) in zip(opening, first, start):
        compare = PAIR if mode == 'two' and o == THREE else o
        if (m ^ old) & compare:
            same = False

    state, end = [], []
    admissions = failures = exits = attempts = 0
    for (memory, old), initial, mid, bits in zip(start, opening, first, down):
        extra = (memory == THREE and old.bit_count() == 2 and same)
        tested = THREE if mid.bit_count() == 1 or extra else initial
        # A full, all-working opener can be followed by a fixed pair.
        later = PAIR if tested == THREE and not mid else tested
        occ = old
        for slot in range(SLOTS):
            wanted = later if slot else initial
            send = wanted & ~occ
            assert send.bit_count() <= 2 and not (send & occ)
            batch = send | occ
            occ = batch & bits
            if not slot:
                assert batch == initial and occ == mid
            admissions += send.bit_count()
            failures += occ.bit_count()
            exits += batch.bit_count()-occ.bit_count()
            attempts += send.bit_count()+batch.bit_count()
        attempts += occ.bit_count()  # Terminal drain if the run ends here.
        end.append((later, occ))
        state.append((tested.bit_count(), occ.bit_count()))
    incoming = sum(old.bit_count() for _, old in start)
    assert exits+sum(k for n, k in state) == admissions+incoming
    assert attempts == 2*admissions+failures+incoming
    return tuple(end), tuple(state), (Q(admissions, SLOTS), Q(failures, SLOTS))


def replay(dim, mode, transition):
    local = [(m, o) for m in range(8) for o in range(8)
             if o & ~m == 0 and ((m.bit_count() == 2 and o in (0, m))
                                 or (m == THREE and o != 0))]
    assert (PAIR, 0) in local
    count = 0
    for start in product(local, repeat=dim):
        plain = tuple((m.bit_count(), o.bit_count()) for m, o in start)
        out = Counter()
        for down in product(range(8), repeat=dim):
            end, state, _ = epoch(start, down, mode, True)
            again, _, rates = epoch(end, down, mode, False)
            assert again == end and rates == copy_rates(state)
            out[state] += 1
            count += 1
        assert {u: Q(c, 8**dim) for u, c in out.items()} == transition[plain]
    for s in transition:
        # A forgotten third live label changes neither service nor the next row.
        plain = tuple((2, 0) if a == (3, 0) else a for a in s)
        assert transition[s] == transition[plain] and copy_rates(s) == copy_rates(plain)
    return count


def options(a):
    """Copy with no new marks. x admissions open, t more distinct labels follow."""
    n, k = a
    j = n-k
    for x in range(min(j, 2)+1):
        for t in range(min(j-x, 2)+1):
            yield k+x, t, x+min(2, x+t)+(SLOTS-2)*min(j, 2)


def certificate(mode, dim, gain, value):
    """Check single probes and every pair of first and second slot counts."""
    @cache
    def probes(s, tests):
        return sum(value(tuple((n+t, k+l) for (n, k), t, l in zip(s, tests, added))) *
                   Q(prod(comb(t, l) for t, l in zip(tests, added)), 1 << sum(tests))
                   for added in product(*(range(t+1) for t in tests)))

    empty = ((0, 0),)*dim
    assert value(empty) == 0
    probe_slack, hold_slack = [], []
    for s in product(ALL, repeat=dim):
        assert abs(value(s)) < 7
        for i, (n, k) in enumerate(s):
            if n < 3:
                loss = value(s)-probes(s, tuple(int(j == i) for j in range(dim)))
                assert loss >= 0
                if mode == 'shared':
                    if (n, k) == (2, 0):
                        assert loss >= Q(56, 100)
                    elif (n, k) == (2, 2):
                        assert loss >= Q(39, 10000)
                    else:
                        assert loss == 0
                probe_slack.append(loss)
        for acts in product(*(options(a) for a in s)):
            start, added, admissions = zip(*acts)
            mid = tuple((t, k) for t, (n, k) in zip(start, s))
            fresh = probes(empty, start)
            if mode != 'flag':
                # On an exact match, slot two must be chosen before the next bit.
                fresh += (probes(mid, added)-value(mid))/(1 << sum(start))
            reward = PRICE*sum(admissions)/SLOTS-sum(k for n, k in s)
            hold_slack.append((value(s)+gain-fresh-reward, s, acts))
    violations = [(v, s) for v, s, acts in hold_slack if v < 0]
    if mode == 'two':
        assert violations == [(-Q(1, 8000), s) for s in
                              [((3, 2), (3, 3)), ((3, 3), (3, 2))]]
    else:
        assert not violations
    assert min(probe_slack) == 0
    return dict(probes=len(probe_slack), profiles=len(hold_slack), violations=violations,
                least_positive_probe_loss=min(v for v in probe_slack if v),
                least_positive_hold_slack=min(v for v, _, _ in hold_slack if v > 0))


def table(gain, value, transition):
    """Reconstruct the small printed bias table and the matched-observation charge."""
    unit = 26579024000
    reps = ((2, 0), (3, 1), (3, 2), (3, 3))
    rows = [[0, 0, 6640596, 3767447692],
            [0, 0, 6585300, 3767447692],
            [6640596, 6585300, 13172301, 3770713531],
            [3767447692, 3767447692, 3770713531, 7534784765]]
    for s, kernel_row in transition.items():
        i, j = (reps.index(a) if a in reps else 0 for a in s)
        cost = -sum(p*value(u) for u, p in kernel_row.items())
        cy, cf = copy_rates(s)
        assert value(s) == PRICE*cy-cf-gain-cost
        assert unit*cost == rows[i][j]
        baseline = [0, rows[0][3], rows[3][3]][s.count((3, 3))]
        assert 0 <= cost-Q(baseline, unit) < Q(1, 2000)
    return dict(scale=unit, scaled_costs=rows)


def main():
    report = {}
    for mode in ('solo', 'flag', 'two', 'shared'):
        dim, y, f, gain, value, transition = policy(mode)
        report[mode] = dict(groups=dim, y=y, f=f, attempts=2*y+f, gain=gain,
                            packet_pairs=replay(dim, mode, transition),
                            certificate=certificate(mode, dim, gain, value))
        if mode == 'shared':
            report[mode]['table'] = table(gain, value, transition)
    separate = 2*report['solo']['gain']
    lower = report['two']['gain']
    optimum = report['shared']['gain']
    flags = report['flag']['gain']
    assert separate == Q(67, 128) and lower == Q(4191, 8000)
    assert optimum-lower == Q(252763, 425264384000) and flags == Q(131, 250)
    assert separate < lower < optimum < flags
    report.update(status='pass', independent_clocks=separate,
                  improvement_over_two=optimum-lower,
                  improvement_over_separate=optimum-separate, gap_to_flags=flags-optimum)
    print(json.dumps(report, default=str, sort_keys=True, indent=2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()

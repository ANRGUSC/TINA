"""Independent rational checks for one spare relay. No imports from the project."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, lcm
import json


def subsets(mask):
    domain = mask
    while mask:
        yield mask
        mask = (mask - 1) & domain
    yield 0


def menu(rows):
    """A matching is a choice of at most one neighboring label per source."""
    choices = [[0] + [1 << j for j in range(row.bit_length()) if row >> j & 1]
               for row in rows]
    assignments = [a for a in product(*choices)
                   if len(set(a) - {0}) == sum(bool(x) for x in a)]
    # No setup. On a total score, two assignments to the same set are equivalent.
    return len(assignments), sorted({sum(a) for a in assignments})


def solve(rows):
    """Eliminate the first N columns. Keep all right hand sides."""
    size = len(rows)
    for i in range(size):
        j = next(j for j in range(i, size) if rows[j][i])
        rows[j], rows[i] = rows[i], rows[j]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j, row in enumerate(rows):
            if i != j and row[i]:
                rows[j] = [x - row[i] * y for x, y in zip(row, rows[i])]
    return [tuple(row[size:]) for row in rows]


def side_masks(s, cutoff):
    """A vector of cutoffs is indexed by the number of live monitor labels."""
    limits = [cutoff] if isinstance(cutoff, int) else cutoff
    size = len(limits)-1
    return [(limits[z.bit_count()], s**z.bit_count() * (1-s)**(size-z.bit_count()))
            for z in range(1 << size)]


def policy(m, s, b, cutoff, flag=False):
    """Price a proposed policy by exact linear equations, with zero-time probes.

    States (i,j,z) record failed and live circuit counts and monitor mask z.
    A probe adds one test immediately. A holding row earns copy rewards per
    slot then samples the state after a fresh opening. The sender can use the
    spare after 1..cutoff failures. cutoff=m+1 denotes full search.
    """
    d, q = m + 1, 1 - s
    side = side_masks(s, cutoff)
    states = [(i, n-i, z) for n in range(d+1) for i in range(n+1) for z in range(len(side))]
    pos = {state: j for j, state in enumerate(states)}
    rows = []
    for i, j, z in states:
        n = i+j
        k, weight = side[z]
        row = [Q(0)] * (len(states)+3)
        row[pos[i, j, z]] = Q(1)
        if n < m or (n == m and 1 <= i <= k):
            row[pos[i+1, j, z]] -= q
            row[pos[i, j+1, z]] -= s
        else:
            wait = k <= m and n == d and 1 <= i <= m
            tests = i + min(m, j) - wait
            row[-3:] = [Q(1), min(m, j) - Q(wait, b), Q(i)]
            for h in range(tests+1):
                for z1, (_, prob) in enumerate(side):
                    row[pos[h, tests-h, z1]] -= prob*comb(tests, h)*q**h*s**(tests-h)
            if wait and not flag:
                # One labelled prefix and one monitor mask reproduce the
                # entire copy observation. The omitted label returns to service.
                w = weight * q**i * s**(m-i)
                row[pos[i, m-i, z]] += w
                row[pos[i+1, j-1, z]] -= w*q
                row[pos[i, j, z]] -= w*s
        rows.append(row)
    # Normalize the expected empty-state bias to zero.
    norm = [Q(0)] * (len(states)+3)
    for z, (_, weight) in enumerate(side):
        norm[pos[0, 0, z]] = weight
    rows.append(norm)
    solution = solve(rows)
    return solution[-1], dict(zip(states, solution))


def packets(m, s, b, cutoff, actions, values, flag=False):
    """Replay labelled states, including startup, one fresh epoch and a copy."""
    (y, f), bias = values
    d, all_bits = m+1, (1 << (m+1))-1
    routes = set(actions)
    side = side_masks(s, cutoff)
    full = side[0][0] > m
    assert all((k > m) == full for k, _ in side)

    def epoch(z, old, live, announced, k):
        # z is the remembered set, old is the entire occupied queue vector.
        if not z:
            z = (1 << m)-1
        opening = z
        if not full and z == all_bits and old != z:
            opening ^= (z ^ old) & -(z ^ old)
        a = opening ^ old
        assert a in routes and not old & a
        mid = opening & ~live
        again = (z == all_bits and mid == old and not announced)
        add = 1 <= mid.bit_count() <= k or again
        end = all_bits if add else opening
        if not mid and end == all_bits:
            end = (1 << m)-1
        c = end ^ mid
        assert c in routes and not mid & c
        after = end & ~live
        # Slots 3..b repeat the now-known working part of end.
        repeat = end ^ after
        assert repeat in routes
        Y = a.bit_count()+c.bit_count()+(b-2)*repeat.bit_count()
        F = mid.bit_count()+(b-1)*after.bit_count()
        exits = opening.bit_count()-mid.bit_count()+(b-1)*repeat.bit_count()
        T = Y+opening.bit_count()+(b-1)*end.bit_count()+after.bit_count()
        # Include terminal recovery and account for any entering packets.
        assert exits+after.bit_count() == Y+old.bit_count()
        assert T == 2*Y+F+old.bit_count()
        return (end, after), Q(Y, b), Q(F, b)

    count = 0
    for z, prior in product(subsets(all_bits), range(len(side))):
        if z.bit_count() not in (0, m, d):
            continue
        for old in subsets(z):
            i = old.bit_count()
            if (z == all_bits and not i) or (z.bit_count() == m and 1 <= i <= side[prior][0]):
                continue
            vy = vf = Q(0)
            for live, now in product(subsets(all_bits), range(len(side))):
                k, prob = side[now]
                (new, occ), _, _ = epoch(z, old, live, flag or now != prior, k)
                copy, cy, cf = epoch(new, occ, live, False, k)
                assert copy == (new, occ)
                h = occ.bit_count()
                waited = new == all_bits and h <= m and not full
                assert cy == min(m, new.bit_count()-h)-Q(waited, b)
                assert cf == h
                mass = prob * s**live.bit_count() * (1-s)**(d-live.bit_count())
                u, v = bias[h, new.bit_count()-h, now]
                vy += mass*u
                vf += mass*v
                count += 1
            if z:
                _, cy, cf = epoch(z, old, z ^ old, False, side[prior][0])
                u, v = bias[i, z.bit_count()-i, prior]
                assert (y+u, f+v) == (cy+vy, cf+vf)
            else:
                assert (vy, vf) == (0, 0)
    return count


def support(m, s, b, actions, price, values, flag=False):
    """Maximize the first two coefficients of an epoch residual.

    R = E[V' - V + r*(U' - U + price*admissions/b - (F+J)/b - gain)].
    An action can depend on all previous observations, never on hidden bits.
    The flag variant splits the histories only AFTER the first decision.
    """
    (y, f), bias = values
    gain = price*y-f
    potential = {ij: price*u-v for ij, (u, v) in bias.items()}
    c = max(potential.values())-min(potential.values())+price*m+abs(gain)+1
    unit = lcm(*(x.denominator for x in (*potential.values(), c, gain, price/b)), b)
    V = {ij: int(unit*v) for ij, v in potential.items()}
    d = m+1
    U = [int(unit*c*(d-n)) for n in range(d+1)]
    g, reward = int(unit*gain), int(unit*price/b)
    a, den = s.numerator, s.denominator

    def mass(n, failures):
        return a**(n-failures)*(den-a)**failures*den**(d-n)

    size = max(z for i, j, z in V).bit_length()
    side = [a**z.bit_count() * (den-a)**(size-z.bit_count()) for z in range(1 << size)]
    # A mask labels each post-opener branch. With announcements, None
    # denotes an extra copy-only branch, even for identical side masks.
    branches = tuple(range(len(side))) + ((None,) if flag else ())
    total = den**(d+size)
    states = 0
    best = None
    for i, j, prior in V:
        n = i+j
        old, seen = (1 << i)-1, (1 << n)-1

        @cache
        def leaf(tested, down, mode):
            # Unnormalized masses under copy and redraw. Keep them together
            # whenever both worlds have exactly the same visible queues.
            h = down.bit_count()
            k = tested.bit_count()
            new = (tested & ~seen).bit_count()
            copy = v0 = v1 = 0
            if mode is not None:
                fresh = side[mode]*mass(k, h)
                v1 += fresh*V[h, k-h, mode]
            if mode == (None if flag else prior) and (down & seen) == old:
                copy = den**size*mass(new, h-i)
                v0 = copy*V[h, n+new-h, prior]
                v1 += copy*(U[n+new]-g)-v0
            return copy, v0, v1

        @cache
        def visit(left, tested, occ, mode):
            optimum = None
            modes = branches if left == b else (mode,)
            for action in actions:
                cost = reward*(action & ~occ).bit_count()-(unit//b)*(action & occ).bit_count()
                updated = tested | occ | action
                x = z = 0
                for fail in subsets(updated ^ tested):
                    down = (occ & tested) | fail
                    payment = cost-(unit//b)*down.bit_count()
                    for branch in modes:
                        copy, u, v = leaf(updated, down, branch)
                        if left > 1:
                            u, v = visit(left-1, updated, down, branch)
                        x += u
                        z += v+copy*payment
                if optimum is None or (x, z) > optimum:
                    optimum = (x, z)
            return optimum

        x, z = visit(b, 0, old, prior)
        residual = (x-total*V[i, j, prior], z-total*U[n])
        states += visit.cache_info().currsize
        best = max(best, (*residual, i, j)) if best else (*residual, i, j)
        visit.cache_clear()
        leaf.cache_clear()
    x, z, i, j = best
    return (Q(x, total*unit), Q(z, total*unit)), (i, j), states


def check(m, s, b, flag=False, cutoffs=None):
    d = m+1
    matchings, actions = menu([(1 << d)-1]*m)
    assert actions == list(range((1 << d)-1))
    if m == 2:
        assert menu((3, 6)) == (8, actions)
        assert menu((1, 6))[1] != actions
    if cutoffs is not None:
        assert all(len(k) == len(cutoffs[0]) for k in cutoffs)
    elif b <= 1+s**(-d):
        cutoffs = [0, d]
    elif flag:
        cutoffs = sorted({0, m-1, m, d})
    else:
        cutoffs = list(range(d+1))
    run = dict(m=m, s=s, b=b, announced=flag, assignments=matchings,
               cutoffs=cutoffs, vertices=[], prices=[], packet_pairs=0, tree_states=0)
    for k in cutoffs:
        values = policy(m, s, b, k, flag)
        y, f = values[0]
        run['packet_pairs'] += packets(m, s, b, k, actions, values, flag)
        if run['vertices']:
            y0, f0 = run['vertices'][-1]
            assert y > y0
            price = (f-f0)/(y-y0)
            assert price > (run['prices'] or [(1-s)/s])[-1]
            residual, state, count = support(m, s, b, actions, price, values, flag)
            assert residual == (0, 0), (m, s, b, k, residual, state)
            run['tree_states'] += count
            run['prices'].append(price)
        run['vertices'].append((y, f))
    assert run['vertices'][0] == (m*s, m*(1-s))
    assert run['vertices'][-1][0] == d*s-s**d
    return run


def fair_example(runs):
    """Check boundary, target mixture, hidden-redraw premium and a false extension."""
    half = Q(1, 2)
    nine, ten = [next(row for row in runs if (row['m'], row['s'], row['b']) ==
                      (2, half, b)) for b in (9, 10)]
    assert nine['prices'] == [Q(9, 7)]
    assert ten['prices'] == [Q(114, 91), Q(90, 71), Q(10, 7)]
    base, first, second, full = ten['vertices']
    assert [base, full] == nine['vertices'] == [(1, 1), (Q(11, 8), Q(83, 56))]
    assert first == (Q(475, 384), Q(83, 64))
    assert second == (Q(839, 640), Q(89, 64))
    target = Q(5, 4)
    weight = (target-first[0])/(second[0]-first[0])
    f = first[1]+weight*(second[1]-first[1])
    ratio = 2+f/target
    assert (weight, ratio) == (Q(25, 142), Q(1083, 355))
    wait_y, wait_f = Q(43, 32), Q(23, 16)
    assert 1+nine['prices'][0]*(wait_y-1)-wait_f == Q(1, 224)
    assert wait_f == second[1]+ten['prices'][-1]*(wait_y-second[0])

    exposed = check(2, half, 10, flag=True)
    y, f = exposed['vertices'][1]
    assert (y, f) == (Q(6, 5), Q(5, 4))
    assert exposed['vertices'][2:] == ten['vertices'][2:]
    gap = 1+ten['prices'][0]*(y-1)-f
    assert gap == Q(1, 1820)
    test = policy(2, half, 10, 1)
    residual, state, count = support(2, half, 10, list(range(7)),
                                     ten['prices'][0], test, flag=True)
    assert residual == (0, Q(1, 455)) and state == (2, 1)
    return dict(announced=exposed, hidden_cost_at_6_over_5_minus_announced=gap,
                hidden_certificate_given_flags=dict(residual=residual,
                    failed_and_live=state, tree_states=count),
                target=target, weight_on_second=weight, ratio=ratio)


def monitored():
    """Independent circuit scores with known side masks after slot one."""
    runs = []
    for s, b, cuts in [
        (Q(1, 2), 10, [(1, 1)]),
        (Q(2, 3), 5, [(1, 0), (1, 1)]),
        (Q(2, 3), 5, [(1, 0, 0), (1, 1, 0), (1, 1, 1)]),
    ]:
        size = len(cuts[0])
        run = check(2, s, b, cutoffs=[(0,)*size]+cuts+[(2,)*size, (3,)*size])
        run['monitor_count'] = size-1
        runs.append(run)
    assert runs[0]['vertices'][1] == (Q(5063, 4160), Q(529, 416))
    return runs


def main():
    half = Q(1, 2)
    cases = [(1, half, b) for b in (2, 5, 6)]
    cases += [(2, half, b) for b in (2, 3, 8, 9, 10, 21)]
    cases += [(2, Q(1, 4), b) for b in (65, 66)]
    cases += [(2, Q(2, 3), b) for b in (4, 5)]
    cases += [(3, half, b) for b in (17, 18)]
    cases += [(3, Q(3, 4), 5), (4, Q(9, 10), 3)]
    runs = [check(*args) for args in cases]
    summary = {key: sum(row[key] for row in runs) for key in ('packet_pairs', 'tree_states')}
    summary.update(cases=len(runs), supports=sum(len(row['prices']) for row in runs))
    print(json.dumps(dict(status='pass', hidden_totals=summary, hidden=runs,
                          circuit_with_monitors=monitored(),
                          fair_example=fair_example(runs)), indent=2, sort_keys=True, default=str))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()

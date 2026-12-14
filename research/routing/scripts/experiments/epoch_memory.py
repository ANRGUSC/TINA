"""History length and stable held decisions at p = 1/2.

Independent of the compressed solver. Retain the exact physical queue in
each hidden world. A set of decisions for every remaining horizon follows
from a finite span contraction certificate. All comparisons are exact.
"""

from fractions import Fraction as F
from itertools import product
import json


# ABC in reading order. A is the high bit. A one denotes a working exit.
PORTS = (4, 2, 1)
MASKS = range(8)
WEIGHTS = (1, 5, 5, 5, 5, 5, 5, 1)
D = 64
K = [[32*(x == y) + WEIGHTS[y] for y in MASKS] for x in MASKS]
ROOTS = [(z, u, v, (0,)*8, 4)
         for z, u, v in product(MASKS, (0, 2, 4, 6), (0, 4))]


def mass(state):
    """Mass of the observed AB then A given the last complete mask."""
    z, ab, a, _, _ = state
    return sum(K[z][u]*K[u][v] for u in (ab, ab+1) for v in range(a, a+4))


def replay(q, mask, old, lane):
    drops = 0
    for _ in range(3):
        if old != lane or q & lane:
            drops += 1
        else:
            q |= lane
        old = lane
        q &= ~mask
    return drops, q


def transition(state, lane, report):
    """Return one report branch and its contribution to immediate loss."""
    z, ab, a, queues, old = state
    u = ab + (report & 1)
    next_ab = a + (report & 2)
    next_a = report & 4
    updated = []
    numerator = 0
    for vc, xbc in product((0, 1), range(4)):
        v = next_ab + vc
        x = next_a + xbc
        # The queues are indexed by (u_C, v_B, v_C) before this epoch
        # and by (v_C, x_B, x_C) after it.
        q = queues[4*(u & 1) + (v & 3)]
        drop, after = replay(q, x, old, lane)
        updated.append(after)
        numerator += K[z][u]*K[u][v]*K[v][x]*drop
    return (u, next_ab, next_a, tuple(updated), lane), K[z][u], numerator


def graph():
    """Close all initial states under every action and every report."""
    states = list(ROOTS)
    index = {s: i for i, s in enumerate(states)}
    graph_rows = []
    for s in states:
        actions = []
        for lane in PORTS:
            edges = []
            cost = 0
            for report in MASKS:
                child, k, loss = transition(s, lane, report)
                if child not in index:
                    index[child] = len(states)
                    states.append(child)
                edges.append((k, index[child]))
                cost += loss
            assert sum(k * mass(states[j]) for k, j in edges) == D*mass(s)
            actions.append((cost, edges))
        graph_rows.append(actions)
    assert len(index) == len(states) == 490
    assert sum(WEIGHTS[s[0]]*mass(s) for s in ROOTS) == 32*D**2
    return states, index, graph_rows


def certify(states, graph_rows):
    """Values after n steps have denominator mass(state) * D**n."""
    v = [0]*len(states)
    policies = {}
    checks = {}
    for n in range(1, 101):
        old = v
        scores = [[loss*D**(n-1) + sum(k*old[j] for k, j in edges)
                   for loss, edges in actions] for actions in graph_rows]
        v = [min(row) for row in scores]
        policy = [tuple(j for j, x in enumerate(row) if x == best)
                  for row, best in zip(scores, v)]
        if n <= 3:
            policies[n] = policy
        if n >= 2:
            assert all(len(opts) == 1 for opts in policy)
        if n >= 3:
            assert policy == policies[3]
        if n in (1, 2, 3, 6, 8):
            checks[n] = str(F(sum(WEIGHTS[s[0]]*x for s, x in zip(ROOTS, v)),
                              32*D**(n+2)))

    # For this fixed policy, every row of P^3 reaches each common column.
    # Products of transition probabilities telescope in the state masses.
    reach = [{i} for i in range(len(states))]
    for _ in range(3):
        reach = [set().union(*(reach[j] for k, j in actions[opts[0]][1]))
                 for actions, opts in zip(graph_rows, policy)]
    common = set.intersection(*reach)
    assert len(common) == 24
    assert all(1 <= mass(s) <= D**2 for s in states)
    epsilon = F(1, D**5)
    assert epsilon == F(1, 2**30)

    # Compare all nonminimal actions at V_99. The residual is V_100 - V_99.
    residual = [F(x-D*y, mass(s)*D**100) for s, x, y in zip(states, v, old)]
    assert max(residual)-min(residual) < F(1, 2**50)
    assert all((cost-best)*2**11 > mass(s)*D**100
               for s, row, best in zip(states, scores, v)
               for cost in row if cost != best)
    assert 3*F(1, 2**50)/epsilon < F(1, 2**11)

    different = {n: sum(a != b for a, b in zip(policies[n], policies[3]))
                 for n in (1, 2)}
    assert all(different.values())
    return policies, dict(held_optima=checks, common_columns=len(common),
                          optimal_sets_differ_from_steady=different,
                          tie_states_at_one=sum(len(a) > 1 for a in policies[1]),
                          residual_span_below='1/2^50', action_gap_above='1/2^11',
                          three_step_common_mass_at_least='1/2^30')


def witnesses(states, index, graph_rows, policies):
    answer = []
    for second, last in ((4, 2), (6, 1)):
        current = index[0, 2, 0, (0,)*8, 4]  # report 000|01|0
        for action, report in ((1, 0), (2, second), (0, 4), (0, 4)):
            assert policies[3][current] == (action,)
            current = graph_rows[current][action][1][report][1]
        # Repeat at A for arbitrarily many additional reports 100.
        assert policies[3][current] == (0,)
        assert graph_rows[current][0][1][4][1] == current
        assert policies[2][current] == (0,)
        final = graph_rows[current][0][1][0][1]
        assert policies[1][final] == (last,)
        costs = [loss for loss, _ in graph_rows[final]]
        margins = [F(x-min(costs), D*mass(states[final])) for x in costs]
        nums = [365, 15, 0] if second == 4 else [476, 0, 111]
        assert margins == [F(x, 448) for x in nums]
        answer.append(dict(second_update=f'{second:03b}', final='ABC'[last],
                           conditional_excess_times_448=nums))
    return answer


def main():
    states, index, graph_rows = graph()
    policies, check = certify(states, graph_rows)
    check.update(states=len(states), p='1/2', direct_backups=100,
                 histories=witnesses(states, index, graph_rows, policies))
    print(json.dumps(check, sort_keys=True, indent=2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    main()

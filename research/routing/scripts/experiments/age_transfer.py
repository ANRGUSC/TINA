"""Exact misspecification experiment for certified queue policies.

Use --detail for all rational rows. No adaptation to the actual law is
permitted in the deployed policy, even in its initial mixing probabilities.
"""

import argparse
import json
from fractions import Fraction as Q
from random import Random

from return_frontier import Graph, Sender, classes, costs, interpolate, validate


def evaluate(model, report, vertex):
    """Use the actual law for the scan, transients and every redraw transition."""
    if vertex == 0:
        return Q(0), Q(0)
    rule = report["vertices"][vertex]["probe_or_hold"]
    rows = [model.row(i, a) for i, a in enumerate(rule)]
    gain, bias = model.evaluate(rule)
    # Independent check of average reward, including multichain solutions.
    for i, row in enumerate(rows):
        f, _ = model.states[i]
        act = rule[i]
        if row.time:
            union = 0
            for a in act:
                union |= a
            assert rule[model.idx[f, union]] == act
        for k, value in enumerate((Q(row.sends, model.b), Q(row.dead))):
            assert model.z*gain[i][k] == sum(w*gain[j][k] for j, w in row.to.items())
            assert model.z*(bias[i][k] + row.time*gain[i][k] - value) == sum(
                w*bias[j][k] for j, w in row.to.items())
    for group in classes(rows):
        mu = model.occupation(rows, group)
        assert model.flow(rows, [mu.get(i, 0) for i in range(len(rows))]) == gain[group[0]]
    return tuple(sum(Q(w, model.z)*gain[model.idx[x]][k] for x, w in model.law.items()
                     if x[0] | x[1] == model.full) for k in (0, 1))


def check_sender(report, i, s, rng):
    """Feed the existing physical sender only observed occupancies, under the new law."""
    sender = Sender(report, i, Q(1, 16))
    mask = resident = 0
    for t in range(800):
        if not t or (t % sender.b == 0 and rng.randrange(16) == 0):
            mask = sum(a for a in sender.labels if rng.randrange(s.denominator) < s.numerator)
        a = sender.send(resident)
        assert all(not (x & resident) and not (x & ~row) for x, row in zip(a, report["graph"]))
        assert sum(bool(x) for x in a) == sum(a).bit_count()
        resident = (resident | sum(a)) & ~mask


def price(report, rho):
    return interpolate(report['vertices'], report['edges'], rho)['price']


def mix(a, b, p):
    return tuple(x+(y-x)*p for x, y in zip(a, b))


def experiment(graph, slots, laws, rho):
    models = {s: Graph(graph, slots, s) for s in laws}
    reports = {s: m.report(rho) for s, m in models.items()}
    for report in reports.values():
        assert report["status"] == 'pass'
        validate(json.loads(json.dumps(report, default=str)))
    rng = Random(713101)
    for assumed, report in reports.items():
        cert = report["answer"]
        i, j, p = cert["left"], cert["right"], cert["right_probability"]
        for actual, m in models.items():
            x, z = [evaluate(m, report, v) for v in (i, j)]
            check_sender(report, i, actual, rng)
            check_sender(report, j, actual, rng)
            y, f = mix(x, z, p)
            assert 0 < y <= m.capacity
            paid = costs(y, f)['price']
            best = price(reports[actual], rho)
            same = price(reports[actual], y)
            assert paid >= same
            if assumed == actual:
                assert y == rho and paid == best
            yield dict(graph=graph, slots=slots, floor=rho, trained=assumed, actual=actual,
                       train_vertices=(i, j), right_probability=p, rate=y, price=paid,
                       true_floor_price=best, shortfall=max(0, rho-y),
                       floor_premium=paid-best if y >= rho else None,
                       own_rate_premium=paid-same)


def run(detail=False):
    rows = []
    for graph, b, rho, grid in [
            ((15, 15), 10, Q(5, 4), ['2/5', '1/2', '3/5', '4/5']),
            ((7, 7), 3, Q(1), ['2/5', '1/2', '3/5', '4/5']),
            ((3, 12, 5), 10, Q(3, 2), ['2/5', '1/2', '3/5', '4/5']),
            ((7, 7), 10, Q(5, 4), ['1/2', '11/20', '3/5', '5/8'])]:
        rows.extend(experiment(graph, b, list(map(Q, grid)), rho))
    cross = [x for x in rows if x['trained'] != x['actual']]
    feasible = [x for x in cross if x['floor_premium'] is not None]
    assert all(x['floor_premium'] >= 0 for x in feasible)
    assert 0 < len(feasible) < len(cross)
    assert all((x['actual'] > x['trained']) == (x['floor_premium'] is not None) for x in cross)
    assert len(feasible) == 24 and sum(x['own_rate_premium'] > 0 for x in cross) == 8
    result = dict(status="pass", rows=len(rows), cross=len(cross), eligible=len(feasible),
                  excess_at_own_rate=sum(x['own_rate_premium'] > 0 for x in cross),
                  max_own_rate_loss=max(cross, key=lambda x: x['own_rate_premium']),
                  max_floor_loss=max(feasible, key=lambda x: x['floor_premium']),
                  max_shortfall=max(cross, key=lambda x: x['shortfall']))
    if detail:
        result["table"] = rows
    return result


if __name__ == '__main__':
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--detail', action='store_true')
    print(json.dumps(run(arg.parse_args().detail), default=str, sort_keys=True, indent=2))

"""Exact HELD support points for three-slot holds and report ages (1,2,3).

support(E,p,price,side) returns (mean deliveries, mean attempts) as Fractions.
Minimize ET-price*EY with side 'min' or 'max' on EY. For price=None maximize
EY, then minimize ET. witness(...) returns the corresponding report program.
Run without arguments for independent checks, or with --help for queries.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache, lru_cache
from itertools import product
import json
from math import gcd

from efficiency_epochs import epoch
from epoch_memory import MASKS, PORTS, ROOTS, WEIGHTS, graph


@cache
def physical():
    """ABC are bits 4,2,1. Report positions are x_A,v_B,u_C in this order."""
    states, _, rows = graph()
    assert states[:64] == ROOTS
    links = []
    for s, row in zip(states, rows):
        z, ab, a, queues, old = s
        actions = []
        for lane, (_, edges) in zip(PORTS, row):
            dest = tuple(j for _, j in edges)
            for u, v, x in product((ab, ab+1), range(a, a+4), MASKS):
                q = queues[4*(u & 1)+(v & 3)]
                after = epoch(q, old, x, lane)[0]
                nxt = states[dest[(x & 4)+(v & 2)+(u & 1)]]
                assert nxt[:3] == (u, v & 6, x & 4)
                assert (nxt[3][4*(v & 1)+(x & 3)], nxt[4]) == after[:2]
            actions.append(dest)
        links.append(tuple(actions))
    return states, links


def kernel(p):
    a, b = p.numerator, p.denominator
    g = gcd(32, b-a)
    K = [[(32*a*(z == u)+(b-a)*w)//g for u, w in enumerate(WEIGHTS)]
         for z in MASKS]
    D = 32*b//g
    assert all(sum(row) == D for row in K)
    return K, D


@lru_cache(maxsize=4)
def model(p):
    """Merge only exact duplicate rows. Index all policies by original state."""
    states, links = physical()
    K, D = kernel(p)
    masses = [sum(K[z][u]*K[u][v] for u in (ab, ab+1) for v in range(a, a+4))
              for z, ab, a, _, _ in states]
    assert sum(WEIGHTS[s[0]]*m for s, m in zip(ROOTS, masses)) == 32*D**2
    rows = {}
    ids = []
    for state, arcs, mass in zip(states, links, masses):
        z, ab, a, queues, old = state
        y = [0]*3
        t = [0]*3
        for u, v, x in product((ab, ab+1), range(a, a+4), MASKS):
            weight = K[z][u]*K[u][v]*K[v][x]
            if weight:
                q = queues[4*(u & 1)+(v & 3)]
                for k, lane in enumerate(PORTS):
                    _, (_, _, _, admitted, spent) = epoch(q, old, x, lane)
                    y[k] += weight*admitted
                    t[k] += weight*spent
        w0, w1 = K[z][ab:ab+2]
        for dest in arcs:
            assert sum((w0, w1)[r & 1]*masses[j] for r, j in enumerate(dest)) == D*mass
        key = w0, w1, tuple(zip(y, t, arcs))
        ids.append(rows.setdefault(key, len(rows)))
    folded = [(w0, w1, [(y, t, tuple(ids[j] for j in dest)) for y, t, dest in row])
              for w0, w1, row in rows]
    return D, ids, folded


@dataclass(frozen=True)
class Program:
    value: tuple
    # With n epochs left, actions[n-1][state] indexes A, B, C by 0, 1, 2.
    actions: tuple

    def trace(self, initial, updates=()):
        """Initial six bits ABC|AB|A, followed by zero or more three-bit reports."""
        if len(initial) != 6 or set(initial)-set('01'):
            raise ValueError('Expected six initial report bits')
        state = int(initial, 2)
        _, links = physical()
        n = len(self.actions)
        out = []
        for report in (*updates, None):
            if n < 1:
                raise ValueError('More decisions than traffic epochs')
            action = self.actions[n-1][state]
            out.append('ABC'[action])
            if report is not None:
                if len(report) != 3 or set(report)-set('01'):
                    raise ValueError('Expected updates of three bits each')
                state = links[state][action][int(report, 2)]
                n -= 1
        return ''.join(out)


@lru_cache(maxsize=64)
def witness(E, p, price=None, side='max'):
    """Return a deterministic minimizing program. The last tie goes to A, B, C."""
    p = F(p)
    if not isinstance(E, int) or E < 1 or not 0 <= p <= 1 or side not in ('min', 'max'):
        raise ValueError('Expected E>=1, 0<=p<=1, side min or max')
    if price is not None:
        price = F(price)
        a, b = price.numerator, price.denominator
    direction = 1 if side == 'min' else -1
    D, ids, rows = model(p)
    pad = 1
    ys = ts = [0]*len(rows)
    program = []
    for _ in range(E):
        yy, tt, choices = [], [], []
        for w0, w1, row in rows:
            best = None
            for k, (y0, t0, (i, j, h, l, m, n, r, s)) in enumerate(row):
                # Even and odd reports have u_C=0 and 1 respectively.
                y = pad*y0 + w0*(ys[i]+ys[h]+ys[m]+ys[r]) + w1*(ys[j]+ys[l]+ys[n]+ys[s])
                t = pad*t0 + w0*(ts[i]+ts[h]+ts[m]+ts[r]) + w1*(ts[j]+ts[l]+ts[n]+ts[s])
                key = (-y, t) if price is None else (b*t-a*y, direction*y)
                if best is None or key < best:
                    best = key
                    action, delivered, attempts = k, y, t
            yy.append(delivered)
            tt.append(attempts)
            choices.append(action)
        program.append(bytes(choices[j] for j in ids))
        ys, ts = yy, tt
        pad *= D
    value = tuple(F(sum(WEIGHTS[s[0]]*v[i] for s, i in zip(ROOTS, ids)), 32*D**2*pad)
                  for v in (ys, ts))
    assert 1 <= value[0] <= 3*E and 2*value[0] <= value[1] <= 12*E+3
    return Program(value, tuple(program))


def support(E, p, price=None, side='max'):
    return witness(E, p, price, side).value


def replay(E, p, program):
    """Small oracle over all complete mask histories, counting actual attempts."""
    K, D = kernel(p)
    y = t = mass = 0
    for history in product(MASKS, repeat=E+3):
        z, u, v = history[:3]
        weight = WEIGHTS[z]
        for i, j in zip(history, history[1:]):
            weight *= K[i][j]
        if not weight:
            continue
        initial = f'{z:03b}{u >> 1:02b}{v >> 2}'
        updates = [f'{(history[j+3]&4)+(history[j+2]&2)+(history[j+1]&1):03b}'
                   for j in range(E-1)]
        q, old = 0, 4
        for char, x in zip(program.trace(initial, updates), history[3:]):
            lane = PORTS['ABC'.index(char)]
            for _ in range(3):
                if old == lane:
                    t += weight
                    q |= lane
                old = lane
                t += weight*q.bit_count()
                y += weight*(q & x).bit_count()
                q &= ~x
        # Drain once after the entire traffic run.
        t += weight*q.bit_count()
        y += weight*q.bit_count()
        mass += weight
    assert mass == 32*D**(E+2)
    return F(y, mass), F(t, mass)


def checks():
    from compare_epochs import compare
    samples = []
    for E, p in ((2, F(0)), (2, F(1, 2)), (3, F(23, 24)), (3, F(1))):
        ref = compare(E, p)
        delivery = support(E, p)
        assert delivery == ref['held_delivery'][:2]
        y, t, _ = ref['held_pooled']
        assert support(E, p, t/y, 'max') == (y, t)
        samples.append(dict(epochs=E, copy=str(p), max_delivery=list(map(str, delivery)),
                            pooled_optimum=list(map(str, (y, t)))))
    for p, theta in ((F(1, 2), F(-1, 3)), (F(15, 16), F(17, 8)), (F(1), F(2))):
        for side in ('min', 'max'):
            policy = witness(2, p, theta, side)
            assert replay(2, p, policy) == policy.value
    for E in (2, 3, 8):
        H = 3*E
        low = F(77*E-9, 32), F(160*E-21, 32)
        mid = F(31*H-13, 32), F(64*H-29, 32)
        assert support(E, 1, 2, 'min') == low
        assert support(E, 1, 2, 'max') == support(E, 1, mid[1]/mid[0]) == mid
        if E >= 3:
            high = F(31*H-12, 32), F(64*H-24, 32)
            assert support(E, 1, 5, 'min') == mid
            assert support(E, 1, 5, 'max') == support(E, 1) == high
    assert len(model(F(1, 2))[2]) == 189
    return dict(status='pass', states=len(physical()[0]), rows_at_half=189,
                mask_replays=6, samples=samples)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--epochs', type=int)
    parser.add_argument('--copy', type=F, default=F(1, 2))
    parser.add_argument('--price', type=F, help='omit to maximize deliveries first')
    parser.add_argument('--side', choices=('min', 'max'), default='max')
    parser.add_argument('--trace', nargs='+', help='initial six bits then three-bit updates')
    args = parser.parse_args()
    if args.epochs is None:
        result = checks()
    else:
        policy = witness(args.epochs, args.copy, args.price, args.side)
        result = dict(epochs=args.epochs, copy=str(args.copy), side=args.side,
                      price=None if args.price is None else str(args.price),
                      delivered=str(policy.value[0]), attempts=str(policy.value[1]))
        if args.trace:
            result['commands'] = policy.trace(args.trace[0], args.trace[1:])
    print(json.dumps(result, indent=2, sort_keys=True))

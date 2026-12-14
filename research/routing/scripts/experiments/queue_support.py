"""Exact queue-only support points for three offers per epoch.

Minimize ET - price*EY. The side selects smaller or larger EY on ties.
Omit price to maximize deliveries and then minimize attempts. A witness
can replay a prefix of pre-offer occupancy masks, starting with zero.
Run without arguments to cross-check short horizons against rate_oracle.
"""
import argparse
from dataclasses import dataclass
from functools import lru_cache
from fractions import Fraction as F
from itertools import permutations, product
from math import gcd
import json
import sys

PORTS = (4, 2, 1)
W = (1, 5, 5, 5, 5, 5, 5, 1)
ROOT = (0, W)
PERMS = {i: [] for i in PORTS}
for ports in permutations(PORTS):
    label = tuple(sum(old for new, old in zip(PORTS, ports) if m & new) for m in range(8))
    PERMS[ports[0]].append((ports, label, tuple(label.index(j) for j in range(8))))


def orient(q, old, belief):
    """Move installed label to A. Sort the other two by their full state."""
    return min(((inverse[q], tuple(belief[m] for m in label)), ports)
               for ports, label, inverse in PERMS[old])


def observe(q, i, belief, a, nxt, p):
    """Condition on the queue observation before a possible boundary redraw."""
    tested = q | (a if i == a else 0)
    w = tuple(b if tested & ~m == nxt else 0 for m, b in enumerate(belief))
    if p is not None:
        b, d = p.numerator, p.denominator
        tot = (d-b)*sum(w)
        w = tuple(32*b*v+tot*k for v, k in zip(w, W))
    g = gcd(*w)
    if not g:
        raise ValueError("Observation has zero probability")
    return tuple(x//g for x in w), g


def transitions(state, p):
    """Prepay both successful hops, then count rejections and failed exits."""
    q, w = state
    rows = []
    for a in PORTS:
        tested = q | (a if a == 4 else 0)
        y = int(a == 4 and not q & a)
        extra = int(a == 4 and bool(q & a))
        children = []
        for q1 in sorted({tested & ~m for m, v in enumerate(w) if v}):
            belief, g = observe(q, 4, w, a, q1, p)
            child, _ = orient(q1, a, belief)
            children.append((g, child))
        attempts = (2*y+extra)*sum(w) + sum(v*(tested & ~m).bit_count()
                                                for m, v in enumerate(w))
        rows.append((y*sum(w), attempts, tuple(children)))
    return tuple(rows)


@lru_cache(maxsize=1)
def model(E, p):
    if not isinstance(E, int) or E < 1 or not 0 <= p <= 1:
        raise ValueError("Use E≥1 and copy probability in [0,1]")
    layers = []
    current = {ROOT: 0}
    den = (32*p.denominator)**(E-1)
    for slot in range(3*E):
        end = slot+1 == 3*E
        update = (slot+1) % 3 == 0 and not end
        num = 32*p.denominator if update else 1
        following = {}
        step = []
        for state in current:
            actions = []
            for y, t, edges in transitions(state, p if update else None):
                assert sum(g*sum(c[1]) for g, c in edges) == sum(state[1])*num
                arcs = () if end else tuple((g, following.setdefault(c, len(following)))
                                            for g, c in edges)
                actions.append((y*den, t*den, arcs))
            step.append(tuple(actions))
        layers.append((current, tuple(step)))
        den //= num
        current = following
    assert den == 1
    return tuple(layers)


@dataclass(frozen=True)
class Program:
    value: tuple
    copy: F
    # One byte per reachable canonical state, in chronological slot order.
    actions: tuple

    def trace(self, queues=(0,)):
        """Return commands on a feasible pre-offer queue prefix. ABC are 4,2,1."""
        queues = tuple(queues)
        if not queues or queues[0] != 0 or len(queues) > len(self.actions):
            raise ValueError('Need 1 to 3E pre-offer masks starting with zero')
        if any(type(q) is not int or not 0 <= q < 8 for q in queues):
            raise ValueError('Each occupancy mask must be an integer from 0 to 7')
        layers = model(len(self.actions)//3, self.copy)
        old, belief = 4, W
        out = []
        for slot, q in enumerate(queues):
            if slot:
                p = self.copy if slot % 3 == 0 else None
                belief, _ = observe(queues[slot-1], old, belief, lane, q, p)
                old = lane
            state, ports = orient(q, old, belief)
            index = layers[slot][0][state]
            lane = ports[self.actions[slot][index]]
            out.append('ABC'[PORTS.index(lane)])
        return ''.join(out)


@lru_cache(maxsize=64)
def witness(E, p, price=None, side='max'):
    """Retain the first canonical action on any remaining exact tie."""
    p = F(p)
    if not isinstance(E, int) or E < 1 or not 0 <= p <= 1 or side not in ('min', 'max'):
        raise ValueError('Expected E>=1, 0<=p<=1, side min or max')
    if price is not None:
        price = F(price)
        a, b = price.numerator, price.denominator
    direction = 1 if side == 'min' else -1
    ys, ts = (), ()
    program = []
    for _, rows in reversed(model(E, p)):
        yy, tt, choices = [], [], bytearray()
        for row in rows:
            best = None
            for k, (y, t, arcs) in enumerate(row):
                for g, j in arcs:
                    y += g*ys[j]
                    t += g*ts[j]
                key = (-y, t) if price is None else (b*t-a*y, direction*y)
                if best is None or key < best:
                    best = key
                    action, delivered, attempts = k, y, t
            yy.append(delivered)
            tt.append(attempts)
            choices.append(action)
        program.append(bytes(choices))
        ys, ts = yy, tt
    scale = 32*(32*p.denominator)**(E-1)
    value = F(ys[0], scale), F(ts[0], scale)
    assert 0 <= value[0] <= 3*E and 2*value[0] <= value[1] <= 12*E+3
    return Program(value, p, tuple(reversed(program)))


def support(E, p, price=None, side='max'):
    """Return exact mean deliveries and mean attempts, including final recovery."""
    return witness(E, p, price, side).value


def replay(E, p, program):
    """Check observed prefixes on physical mask words, charging attempts directly."""
    p = F(p)
    assert program.copy == p and len(program.actions) == 3*E
    a, b = p.numerator, p.denominator
    y = t = mass = 0
    seen = {(): ''}
    paths = ((x,)*E for x in range(8)) if p == 1 else product(range(8), repeat=E)
    for masks in paths:
        weight = W[masks[0]]
        for x, z in zip(masks, masks[1:]):
            weight *= 32*a*(x == z) + (b-a)*W[z]
        if not weight:
            continue
        q, old = 0, 4
        prefix = ()
        for slot in range(3*E):
            prefix += (q,)
            if prefix not in seen:
                seen[prefix] = program.trace(prefix)
                assert seen[prefix][:-1] == seen[prefix[:-1]]
            lane = PORTS['ABC'.index(seen[prefix][-1])]
            if old == lane:
                t += weight
                q |= lane
            old = lane
            t += weight*q.bit_count()
            live = masks[slot//3]
            y += weight*(q & live).bit_count()
            q &= ~live
        t += weight*q.bit_count()
        y += weight*q.bit_count()
        mass += weight
    assert mass == 32*(32*b)**(E-1)
    return F(y, mass), F(t, mass)


def checks():
    """Compare both exposed ends at every edge slope of the independent hull."""
    from rate_oracle import queue

    answer = []
    tests = [(e, 1-c/e) for e in (1, 2, 3) for c in (F(0), F(1, 8), F(1))]
    tests.extend([(2, F(0)), (3, F(1, 2))])
    slopes = replays = 0
    for E, p in tests:
        hull = [pt[:2] for pt in queue(E, p)]
        assert support(E, p) == hull[-1]
        assert support(E, p, F(-1, 3)) == hull[0] == (0, 0)
        policies = {witness(E, p)}
        for left, right in zip(hull, hull[1:]):
            theta = (right[1]-left[1])/(right[0]-left[0])
            for side, point in (('min', left), ('max', right)):
                policy = witness(E, p, theta, side)
                assert policy.value == point
                policies.add(policy)
            slopes += 1
        for policy in policies:
            assert replay(E, p, policy) == policy.value
            replays += 1
        answer.append(dict(epochs=E, copy=p, vertices=len(hull),
                           states=sum(len(rows) for _, rows in model(E, p))))
    try:
        witness(2, 1).trace([0, 7])
    except ValueError as exc:
        assert 'zero probability' in str(exc)
    else:
        raise AssertionError('Impossible occupancy was accepted')
    return dict(status='pass', slopes=slopes, policy_replays=replays, cases=answer)


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--epochs', type=int, default=2,
                        help='positive integer, memory can grow rapidly above five')
    parser.add_argument('--copy', type=F, default=F(1, 2))
    parser.add_argument('--price', type=F, help='omit to maximize deliveries first')
    parser.add_argument('--side', choices=('min', 'max'), default='max')
    parser.add_argument('--trace', nargs='+', type=int,
                        help='pre-offer masks starting with 0, with ABC bits 4,2,1')
    parser.add_argument('--check', action='store_true', help='also run short oracle checks')
    args = parser.parse_args()
    if args.epochs > 5:
        print('Warning: the exact state graph may need substantial memory above five epochs.',
              file=sys.stderr)
    try:
        policy = witness(args.epochs, args.copy, args.price, args.side)
        result = dict(epochs=args.epochs, copy=args.copy, price=args.price, side=args.side,
                      delivered=policy.value[0], attempts=policy.value[1],
                      states_per_slot=[len(layer) for layer in policy.actions])
        if args.trace:
            result['commands'] = policy.trace(args.trace)
    except ValueError as exc:
        parser.error(str(exc))
    if args.check or len(sys.argv) == 1:
        result['checks'] = checks()
    print(json.dumps(result, default=str, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()

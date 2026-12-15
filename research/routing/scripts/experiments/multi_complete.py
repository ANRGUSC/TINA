"""Exact limiting price on K_{m,d}, hidden common redraws and iid live bits.

Run without arguments for the deterministic checks. No numerical LP solver.
A policy row is [] for a probe, or the increasing sizes of a nested hold.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import comb
import json
import sys
from typing import NamedTuple


class Action(NamedTuple):
    z: tuple
    y: Q
    f: Q
    to: dict


class Support(NamedTuple):
    slope: Q
    gain: Q
    point: tuple
    policy: tuple
    value: tuple
    returns: dict


def solve(matrix, rhs):
    """Eliminate over the rationals. Each right side is a column of rhs."""
    n = len(matrix)
    rows = [list(a)+list(b) for a, b in zip(matrix, rhs)]
    for i in range(n):
        j = next((j for j in range(i, n) if rows[j][i]), None)
        if j is None:
            raise ArithmeticError('singular policy equations')
        rows[i], rows[j] = rows[j], rows[i]
        pivot = rows[i][i]
        rows[i] = [x/pivot for x in rows[i]]
        for j in range(i+1, n):
            coeff = rows[j][i]
            if coeff:
                rows[j] = [x-coeff*y for x, y in zip(rows[j], rows[i])]
    for i in reversed(range(n)):
        for j in range(i+1, n):
            if rows[i][j]:
                for k in range(n, len(rows[i])):
                    rows[i][k] -= rows[i][j]*rows[j][k]
    return [tuple(row[n:]) for row in rows]


def mean(dist, v):
    return sum(p*v[j] for j, p in dist.items())


def price(x):
    y, f = x
    return 2+f/y if y else None


def slope(a, b):
    return (b[1]-a[1])/(b[0]-a[0])


class Complete:
    def __init__(self, m, d, b, s):
        s = Q(s)
        if not (1 <= m <= d and b >= 2 and 0 < s < 1):
            raise ValueError('require 1 <= sources <= relays, slots >= 2 and 0 < live < 1')
        self.m, self.d, self.b, self.s, self.q = m, d, b, s, 1-s
        self.states = [(h, n-h) for n in range(d+1) for h in range(n+1)]
        self.index = {x: i for i, x in enumerate(self.states)}
        self.root = self.index[0, m]
        self.capacity = sum(min(j, m)*comb(d, j)*s**j*(1-s)**(d-j) for j in range(d+1))
        self.base = (m*s, m*(1-s))
        self.dist, self.rows, self.evaluations, self.solutions = {}, {}, {}, {}
        self.fixed = tuple(() if h+l < m else (min(m, l),) for h, l in self.states)
        self.full = tuple(() if h+l < d and l < m else (min(m, l),)
                          for h, l in self.states)

    def batch(self, h, l, n):
        key = (h, l, n)
        if key not in self.dist:
            self.dist[key] = {self.index[h+j, l+n-j]:
                              comb(n, j)*self.q**j*self.s**(n-j) for j in range(n+1)}
        return self.dist[key]

    def action(self, i, z):
        if (i, z) in self.rows:
            return self.rows[i, z]
        h, l = self.states[i]
        if not z:
            assert h+l < self.d
            a = Action(z, Q(0), Q(0), self.batch(h, l, 1))
        else:
            assert len(z) <= self.b and tuple(sorted(set(z))) == z
            assert 0 <= z[0] and z[-1] <= min(self.m, l)
            # Enumerate the entire disagreeing batch before ending the prefix.
            # Only one labelled outcome continues, even after simultaneous tests.
            out = {}
            start = (0, 0)
            mass = Q(1)
            for j, k in enumerate(z):
                n = h+k-sum(start)
                for dst, p in self.batch(*start, n).items():
                    out[dst] = out.get(dst, 0)+mass*p
                start = (h, k)
                if j+1 < len(z):
                    mass = self.q**h*self.s**k
                    out[self.index[start]] -= mass
            out = {t: p for t, p in out.items() if p}
            assert min(out.values()) > 0 and sum(out.values()) == 1
            count = sum(z)+(self.b-len(z))*z[-1]
            a = Action(z, Q(count, self.b), Q(h), out)
        self.rows[i, z] = a
        return a

    def equations(self, policy):
        # Replace the bias column at (0,m) by elapsed time. Every policy we
        # evaluate probes up to at least m, hence has a single recurrent class.
        n = len(self.states)
        assert all(not z or sum(self.states[i]) >= self.m for i, z in enumerate(policy))
        rows = [self.action(i, z) for i, z in enumerate(policy)]
        matrix = []
        for i, a in enumerate(rows):
            row = [Q(0)]*n
            row[i] = Q(1)
            for t, p in a.to.items():
                row[t] -= p
            row[self.root] = Q(bool(a.z))
            matrix.append(row)
        return rows, matrix

    def evaluate(self, policy):
        if policy not in self.evaluations:
            acts, matrix = self.equations(policy)
            bias = solve(matrix, [(a.y, a.f) for a in acts])
            point = bias[self.root]
            bias[self.root] = (Q(0), Q(0))
            self.evaluations[policy] = point, list(zip(*bias))
        return self.evaluations[policy]

    def occupation(self, policy, point):
        """Recover stationary frequencies and check original balance, including probes."""
        acts, matrix = self.equations(policy)
        sol = solve(list(zip(*matrix)), [(Q(i == self.root),) for i in range(len(acts))])
        weights = [w for w, in sol]
        incoming = [Q(0)]*len(acts)
        for w, a in zip(weights, acts):
            for dst, p in a.to.items():
                incoming[dst] += w*p
        assert weights == incoming and min(weights) >= 0
        assert sum(w for w, a in zip(weights, acts) if a.z) == 1
        assert point == (sum(w*a.y for w, a in zip(weights, acts)),
                         sum(w*a.f for w, a in zip(weights, acts)))
        return weights

    def best(self, h, l, L, g, v):
        """Optimize all holds by a backward recursion, plus the optional probe."""
        u = min(self.m, l)
        future = {}
        for i in range(min(self.b, u+1), 0, -1):
            curr = {}
            for j in range(i-1, u+1):
                choice = Q(0), ()
                for k, (extra, tail) in future.items():
                    if k > j:
                        diff = mean(self.batch(h, j, k-j), v)-v[self.index[h, j]]
                        more = L*Q(self.b-i, self.b)*(k-j)+self.q**h*self.s**j*diff
                        choice = max(choice, (more+extra, (k,)+tail))
                curr[j] = choice
            future = curr
        ans = max((L*j-h-g+mean(self.batch(0, 0, h+j), v)+more, (j,)+tail)
                  for j, (more, tail) in future.items())
        if h+l < self.d:
            ans = max(ans, (mean(self.batch(h, l, 1), v), ()))
        return ans

    def verify(self, L, g, v, policy):
        """Independent forward prefix bounds certify every Bellman inequality."""
        returns = {}
        for i, (h, l) in enumerate(self.states):
            a = self.action(i, policy[i])
            assert v[i] == L*a.y-a.f-g*bool(a.z)+mean(a.to, v)
            if h+l < self.d:
                assert v[i] >= self.q*v[self.index[h+1, l]]+self.s*v[self.index[h, l+1]]
            # Extend a prefix of size j, each time retaining the maximum
            # over all earlier prefixes. Every prefix can stop immediately.
            u = min(self.m, l)
            scores = [L*j-h-g+mean(self.batch(0, 0, h+j), v) for j in range(u+1)]
            assert max(scores) <= v[i]
            for step in range(1, min(self.b, u+1)):
                scores = [None]*step + [
                    max(scores[j]+L*(k-j)*Q(self.b-step, self.b)
                        + self.q**h*self.s**j*(mean(self.batch(h, j, k-j), v)
                                               - v[self.index[h, j]])
                        for j in range(step-1, k)) for k in range(step, u+1)]
                assert max(scores[step:]) <= v[i]
            if a.z and a.z[-1] < l:
                # On an unchanged observation, test omitted labels sparsely
                # until the first failure or this many live marks.
                j = a.z[-1]
                while v[self.index[h, j]] != v[i]:
                    assert j < l
                    assert v[self.index[h, j]] == mean(self.batch(h, j, 1), v)
                    j += 1
                returns[i] = j
        return returns

    def support(self, L):
        if L in self.solutions:
            return self.solutions[L]
        assert L >= self.q/self.s
        policy = self.fixed
        if self.solutions:
            policy = self.solutions[min(self.solutions, key=lambda t: abs(L-t))].policy
        tried = set()
        while True:
            if policy in tried:
                raise ArithmeticError('policy improvement repeated a policy')
            tried.add(policy)
            (y, f), (vy, vf) = self.evaluate(policy)
            g = L*y-f
            v = [L*a-b for a, b in zip(vy, vf)]
            updated = list(policy)
            for i, (h, l) in enumerate(self.states):
                if h+l >= self.m:
                    reward, z = self.best(h, l, L, g, v)
                    assert reward >= v[i]
                    if reward > v[i]:  # retain the current action on every tie
                        updated[i] = z
            if tuple(updated) == policy:
                v = tuple(a-v[0] for a in v)
                returns = self.verify(L, g, v, policy)
                self.occupation(policy, (y, f))
                result = Support(L, g, (y, f), policy, v, returns)
                self.solutions[L] = result
                return result
            policy = tuple(updated)

    def frontier(self):
        origin = (Q(0), Q(0))
        assert self.evaluate(self.fixed)[0] == self.base
        top = self.evaluate(self.full)[0]
        assert top[0] == self.capacity
        self.occupation(self.fixed, self.base)
        self.occupation(self.full, top)
        points = [origin, self.base]
        if top != self.base:
            points.append(top)
        i = 0
        while i+1 < len(points):
            a, b = points[i:i+2]
            L = slope(a, b)
            opt = self.support(L)
            gap = opt.gain-(L*a[0]-a[1])
            assert gap >= 0
            if gap:
                assert a[0] < opt.point[0] < b[0]
                points.insert(i+1, opt.point)
            else:
                i += 1
        # A slope exactly at a tie can initially return a collinear policy.
        corners = []
        for point in points:
            while len(corners) >= 2 and slope(*corners[-2:]) == slope(corners[-1], point):
                corners.pop()
            corners.append(point)
        edges = [self.support(slope(a, b)) for a, b in zip(corners, corners[1:])]
        assert all(a.slope < b.slope for a, b in zip(edges, edges[1:]))
        for a, b, opt in zip(corners, corners[1:], edges):
            assert opt.slope*a[0]-a[1] == opt.gain == opt.slope*b[0]-b[1]
        vertices = []
        for j, (y, f) in enumerate(corners):
            info = dict(y=y, f=f, attempts=2*y+f, price=price((y, f)))
            if j == 0:
                info.update(rule='silence')
            elif j == 1:
                info.update(rule='fixed matching')
            elif j == len(corners)-1:
                info.update(rule='full search')
            else:
                # A strict interior slope exposes only this point. All
                # admissible returns along a tie have its two coordinates.
                opt = self.support((edges[j-1].slope+edges[j].slope)/2)
                assert opt.point == (y, f)
                info.update(rule='table', probe_or_hold=opt.policy,
                            return_live_counts=opt.returns, exposing_slope=opt.slope,
                            bias=opt.value)
            vertices.append(info)
        return vertices, edges

    def report(self, floor=None):
        if floor is not None and floor < 0:
            raise ValueError('floor must be nonnegative')
        out = dict(sources=self.m, relays=self.d, slots=self.b, live=self.s,
                   capacity=self.capacity, status='pass')
        if floor is not None and floor > self.capacity:
            return dict(out, status='infeasible', floor=floor)
        vertices, edges = self.frontier()
        out.update(state_order=self.states, vertices=vertices,
                   edges=[dict(slope=e.slope, gain=e.gain, bias=e.value) for e in edges],
                   policies_evaluated=len(self.evaluations))
        if floor is not None:
            for i, (a, b, e) in enumerate(zip(vertices, vertices[1:], edges)):
                if a['y'] <= floor <= b['y']:
                    p = (floor-a['y'])/(b['y']-a['y'])
                    f = a['f']+p*(b['f']-a['f'])
                    assert 0 <= p <= 1 and f == e.slope*floor-e.gain
                    out['answer'] = dict(floor=floor, f=f, attempts=2*floor+f,
                                         price=price((floor, f)), left=i, right=i+1,
                                         right_probability=p, slope=e.slope, gain=e.gain)
                    break
            assert 'answer' in out
        return out


def explicit(problem):
    """Small-instance cross-check without the compact maximization recursion."""
    count = 0
    for i, (h, l) in enumerate(problem.states):
        u = min(l, problem.m)
        for size in range(1, min(u+1, problem.b)+1):
            for z in combinations(range(u+1), size):
                a = problem.action(i, z)
                for opt in problem.solutions.values():
                    assert opt.slope*a.y-a.f+mean(a.to, opt.value) <= opt.gain+opt.value[i]
                    count += 1
    return count


def checks():
    results = []
    for m, d, b, s, floor, expected in [
        (1, 1, 2, Q(1, 3), Q(1, 4), 4),
        (2, 3, 9, Q(1, 2), Q(5, 4), Q(107, 35)),
        (2, 3, 10, Q(1, 2), Q(5, 4), Q(1083, 355)),
        (2, 4, 10, Q(1, 2), Q(3, 2), Q(332375, 107586)),
        (2, 4, 145, Q(1, 2), Q(13, 8), 2+Q(1377, 728)*Q(8, 13)),
        (2, 5, 10, Q(1, 2), Q(3, 2), Q(332375, 107586)),
        (3, 5, 4, Q(2, 3), Q(7, 4), Q(5, 2)),
    ]:
        problem = Complete(m, d, b, s)
        r = problem.report(floor)
        assert r['answer']['price'] == expected
        r['explicit_hold_checks'] = explicit(problem)
        if (m, d, b) == (2, 4, 10):
            four = r['vertices']
        if (m, d, b) == (2, 5, 10):
            assert len(r['vertices']) == 10
            assert all((x['y'], x['f']) == (y['y'], y['f'])
                       for x, y in zip(four[:-1], r['vertices']))
            assert r['edges'][5]['slope'] == Q(144178, 100387)
            assert r['vertices'][-1]['f'] == Q(83169, 37856)
            high = problem.report(Q(13, 8))['answer']
            assert four[-1]['f']-high['f'] == Q(234577, 2982928)
            r['four_relay_capacity'] = high
        results.append({k: v for k, v in r.items() if k not in ('state_order', 'edges', 'vertices')}
                       | dict(corners=[(p['y'], p['f']) for p in r['vertices']]))
    assert Complete(1, 2, 2, Q(1, 2)).report(1)['status'] == 'infeasible'
    assert Complete(1, 1, 2, Q(1, 2)).report(0)['answer']['price'] is None
    return dict(status='pass', checks=results)


def rational(text):
    try:
        return Q(text)
    except (ValueError, ZeroDivisionError) as exc:
        raise argparse.ArgumentTypeError('expected a rational number') from exc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources', type=int, required=True)
    parser.add_argument('--relays', type=int, required=True)
    parser.add_argument('--slots', type=int, required=True)
    parser.add_argument('--live', type=rational, default=Q(1, 2))
    parser.add_argument('--floor', type=rational)
    if len(sys.argv) == 1:
        result = checks()
    else:
        a = parser.parse_args()
        try:
            result = Complete(a.sources, a.relays, a.slots, a.live).report(a.floor)
        except ValueError as err:
            parser.error(str(err))
    print(json.dumps(result, indent=2, sort_keys=True, default=str))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()

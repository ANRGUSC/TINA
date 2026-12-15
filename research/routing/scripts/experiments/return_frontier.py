"""Exact limiting queue prices for a labelled matching graph on a hidden clock.

Example: --graph 3 12 21 --slots 10 --live 1/2 --floor 7/4
An integer action probes a single bit. A list sends those matching masks,
repeating the last through the epoch. Run without arguments for self-tests.
"""
import argparse
from fractions import Fraction as Q
from functools import cache
import json
from math import gcd, lcm
import sys
from typing import NamedTuple


def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


@cache
def bits(mask):
    return tuple(1 << i for i in range(mask.bit_length()) if mask >> i & 1)


@cache
def subsets(mask):
    a, items = mask, []
    while a:
        items.append(a)
        a = (a-1) & mask
    return (0, *reversed(items))


def assignments(graph):
    """One injection witnessing each send mask. Zero denotes an idle source."""
    menu = {0: ()}
    for row in graph:
        new = {}
        for a, sends in menu.items():
            for i in (0, *bits(row & ~a)):
                new.setdefault(a | i, sends + (i,))
        menu = new
    return menu


def solve(rows, cols):
    """Sparse integer elimination with one or more rational right sides."""
    n = len(rows)
    for i, (row, col) in enumerate(zip(rows, cols)):
        m = lcm(*(x.denominator for x in col))
        rows[i] = {j: m*a for j, a in row.items() if a}
        rows[i].update({n+j: int(m*a) for j, a in enumerate(col) if a})
    for i in range(n):
        candidates = (k for k in range(i, n) if i in rows[k])
        p = min(candidates, key=lambda k: len(rows[k]), default=None)
        check(p is not None, 'singular evaluation')
        rows[p], rows[i] = rows[i], rows[p]
        pivot = rows[i]
        for k in range(i+1, n):
            row = rows[k]
            if i not in row:
                continue
            d = gcd(row[i], pivot[i])
            u, v = pivot[i]//d, row[i]//d
            tmp = {j: a*u for j, a in row.items()}
            for j, a in pivot.items():
                tmp[j] = tmp.get(j, 0)-a*v
            d = gcd(*tmp.values()) or 1
            rows[k] = {j: a//d for j, a in tmp.items() if a}
    out = [None]*n
    for i in reversed(range(n)):
        row = rows[i]
        out[i] = tuple((Q(row.get(n+k, 0)) - sum(
            a*out[j][k] for j, a in row.items() if i < j < n))/row[i]
                       for k in range(len(cols[i])))
    return out


def classes(rows):
    """Closed communicating classes by forward and reverse reachability."""
    reverse = [[] for _ in rows]
    for i, a in enumerate(rows):
        for j in a.to:
            reverse[j].append(i)

    def reach(i, edges):
        seen, stack = {i}, [i]
        while stack:
            for j in edges(stack.pop()):
                if j not in seen:
                    stack.append(j)
                    seen.add(j)
        return seen

    unseen = set(range(len(rows)))
    while unseen:
        i = min(unseen)
        # Walk to a sink component, removing upstream states along the way.
        while True:
            upstream = reach(i, reverse.__getitem__)
            downstream = reach(i, lambda j: rows[j].to)
            unseen -= upstream
            if downstream <= upstream:
                yield sorted(downstream)
                break
            i = min(downstream-upstream)
            if i not in unseen:
                break


class Row(NamedTuple):
    time: int
    sends: int
    dead: int
    to: dict


class Support(NamedTuple):
    slope: Q
    gain: Q
    point: tuple
    value: tuple
    actions: tuple
    weights: tuple


def slope(a, b):
    return (b[1]-a[1])/(b[0]-a[0])


def costs(y, f):
    return dict(y=y, f=f, attempts=2*y+f, price=2+f/y if y else None)


class Graph:
    def __init__(self, graph, slots, live=Q(1, 2)):
        self.graph, self.b, self.s = tuple(graph), slots, Q(live)
        if not graph or min(graph) < 0 or not max(graph) or slots < 2 or not 0 < self.s < 1:
            raise ValueError('use nonnegative masks covering a label, slots >= 2 and 0 < live < 1')
        self.menu = assignments(self.graph)
        self.full = full = sum(i for i in self.menu if i.bit_count() == 1)
        self.d = full.bit_count()
        self.states = [(f, l) for f in subsets(full) for l in subsets(full ^ f)]
        self.idx = {x: i for i, x in enumerate(self.states)}
        self.opts = {l: tuple(a for a in self.menu if not a & ~l) for l in subsets(full)}
        self.best = {l: max(a, key=int.bit_count) for l, a in self.opts.items()}
        den, num = self.s.denominator, self.s.numerator
        self.z = den**self.d
        self.law = {(f, l): (den-num)**f.bit_count()*num**l.bit_count()*
                    den**(full ^ f ^ l).bit_count() for f, l in self.states}
        self.capacity = Q(sum(self.law[full ^ l, l]*self.best[l].bit_count()
                              for l in subsets(full)), self.z)
        self.probes = [[(a, self.idx[f | a, l], self.idx[f, l | a])
                        for a in bits(full ^ f ^ l)] for f, l in self.states]
        self.reveal = {(f, c, a): tuple((self.idx[f | w, c | (a ^ w)],
                                         self.law[f | w, c | (a ^ w)])
                                        for w in subsets(a))
                       for f, c in self.states for a in subsets(full ^ f ^ c)}
        self.rows, self.evaluations, self.supports = {}, {}, {}

    def row(self, i, action):
        """Read the actual policy row by replaying every possible fresh mask."""
        if (i, action) in self.rows:
            return self.rows[i, action]
        f, l = self.states[i]
        if isinstance(action, int):
            check(action in bits(self.full ^ f ^ l), 'illegal probe')
            p = int(self.s*self.z)
            row = Row(0, 0, 0, {self.idx[f | action, l]: self.z-p,
                                self.idx[f, l | action]: p})
        else:
            check(1 <= len(action) <= self.b and all(a in self.opts[l] for a in action),
                  'illegal schedule')
            to = {}
            for down in subsets(self.full):
                seen, resident = 0, f
                for a in action:
                    check(not a & resident, 'blocked admission')
                    seen |= resident | a
                    resident = (resident | a) & down
                    if resident != f:
                        break
                j = self.idx[resident, seen ^ resident]
                to[j] = to.get(j, 0)+self.law[down, self.full ^ down]
            count = sum(a.bit_count() for a in action)+(self.b-len(action))*action[-1].bit_count()
            row = Row(1, count, f.bit_count(), to)
        check(sum(row.to.values()) == self.z, 'row mass')
        self.rows[i, action] = row
        return row

    def matrix(self, rows, indices, anchor=None):
        """Restriction of z(I-P), with an optional column replaced by z times duration."""
        pos = {i: j for j, i in enumerate(indices)}
        matrix = []
        for i in indices:
            r = {pos[j]: -w for j, w in rows[i].to.items() if j in pos}
            r[pos[i]] = r.get(pos[i], 0)+self.z
            if anchor is not None:
                r[pos[anchor]] = self.z*rows[i].time
            matrix.append(r)
        return matrix

    def occupation(self, rows, group):
        matrix = self.matrix(rows, group, group[0])
        trans = [{} for _ in group]
        for i, r in enumerate(matrix):
            for j, v in r.items():
                trans[j][i] = v
        w = solve(trans, [(self.z*int(i == 0),) for i in range(len(group))])
        return {i: t for i, (t,) in zip(group, w)}

    def evaluate(self, policy):
        """First two coefficients for each of the two rewards at discount 1-e."""
        if policy in self.evaluations:
            return self.evaluations[policy]
        rows = [self.row(i, a) for i, a in enumerate(policy)]
        groups = list(classes(rows))
        n, z = len(rows), self.z
        gain, bias = [None]*n, [None]*n
        single = len(groups) == 1
        for group in groups:
            # With one class the bias offset is immaterial. Solve transient
            # and recurrent states together, anchored in the recurrent class.
            ids = range(n) if single else group
            sol = solve(self.matrix(rows, ids, group[0]),
                        [(z*rows[i].sends, z*self.b*rows[i].dead) for i in ids])
            g = sol[ids.index(group[0])]
            sol[ids.index(group[0])] = (Q(0), Q(0))
            for i, v in zip(ids, sol):
                gain[i], bias[i] = g, v
            if not single:
                # The Laurent coefficient satisfies mu T P bias = 0 per class.
                mu = self.occupation(rows, group)
                shift = [sum(mu[i]*sum(w*bias[j][k] for j, w in rows[i].to.items())
                             for i in group if rows[i].time)/z for k in (0, 1)]
                for i in group:
                    bias[i] = tuple(a-b for a, b in zip(bias[i], shift))
        transient = [i for i in range(n) if gain[i] is None]
        if transient:
            for vec in (gain, bias):
                rhs = []
                for i in transient:
                    r = rows[i]
                    v = [sum(w*vec[j][k] for j, w in r.to.items() if vec[j] is not None)
                         for k in (0, 1)]
                    if vec is bias and r.time:
                        v[0] += z*(r.sends-gain[i][0])
                        v[1] += z*(self.b*r.dead-gain[i][1])
                    rhs.append(v)
                sol = solve(self.matrix(rows, transient), rhs)
                for i, v in zip(transient, sol):
                    vec[i] = v
        result = tuple(tuple((y/self.b, f/self.b) for y, f in vec) for vec in (gain, bias))
        self.evaluations[policy] = result
        return result

    def maximize(self, price, gain, bias):
        """Optimize all holds by their union, then compare probes. Exact integers."""
        unit = lcm(price.denominator*self.b, *(x.denominator for x in gain+bias))
        z = self.z
        sc = int(price*unit/self.b)*z
        G, V = ([int(x*unit) for x in vec] for vec in (gain, bias))
        jumps = {}
        for x, events in self.reveal.items():
            j = self.idx[x[:2]]
            jumps[x] = (sum((G[i]-G[j])*p for i, p in events),
                        sum((V[i]-V[j])*p for i, p in events))
        greedy, improved = [], []
        for f in subsets(self.full):
            vacant = self.full ^ f
            prefix = {}
            for a in self.opts[vacant]:
                dg, dv = jumps[0, 0, f | a]
                prefix[a] = G[0]*z+dg, V[0]*z+dv+sc*a.bit_count(), (a,)
            best = {}
            for k in range(1, min(self.b, 1+vacant.bit_count())+1):
                new = {}
                for c, (g, v, tr) in prefix.items():
                    tail = self.best[c]
                    path = tr+(tail,) if k < self.b and tr[-1] != tail else tr
                    cand = g, v-g+sc*(self.b-k)*tail.bit_count(), path
                    if c not in best or cand > best[c]:
                        best[c] = cand
                    if k == self.b:
                        continue
                    for a in self.opts[vacant]:
                        if a & ~c:
                            dg, dv = jumps[f, c, a & ~c]
                            nxt = g+dg, v+dv+sc*a.bit_count(), tr+(a,)
                            if c | a not in new or nxt > new[c | a]:
                                new[c | a] = nxt
                prefix = new
                if not prefix:
                    break
            for l in subsets(vacant):
                i = self.idx[f, l]
                g, v, act = max(best[c] for c in subsets(l) if c in best)
                v -= f.bit_count()*unit*z
                p = int(self.s*z)
                for a, dead, live in self.probes[i]:
                    t = ((z-p)*G[dead]+p*G[live], (z-p)*V[dead]+p*V[live])
                    if t > (g, v):
                        (g, v), act = t, a
                check((g, v) >= (G[i]*z, V[i]*z), 'row improvement missed incumbent')
                greedy.append(act)
                improved.append((g, v) > (G[i]*z, V[i]*z))
        return tuple(greedy), improved

    def support(self, price):
        price = Q(price)
        if price in self.supports:
            return self.supports[price]
        check(price >= 0, 'negative slope')
        if self.supports:
            policy = self.supports[min(self.supports, key=lambda t: abs(price-t))].actions
        else:
            policy = tuple(p[0][0] if p else (self.best[l],)
                           for p, (f, l) in zip(self.probes, self.states))
        tried = set()
        while True:
            check(policy not in tried, 'repeated policy')
            tried.add(policy)
            gain, bias = (tuple(price*y-f for y, f in vec) for vec in self.evaluate(policy))
            greedy, improve = self.maximize(price, gain, bias)
            if not any(improve):
                break
            policy = tuple(a if better else old for a, old, better in zip(greedy, policy, improve))
        check(len(set(gain)) == 1, 'nonconstant optimal gain')
        v = tuple(x-bias[0] for x in bias)
        rows = [self.row(i, a) for i, a in enumerate(greedy)]
        mu = self.occupation(rows, next(classes(rows)))
        weights = tuple(mu.get(i, Q(0)) for i in range(len(rows)))
        point = self.flow(rows, weights)
        check(price*point[0]-point[1] == gain[0], 'wrong objective')
        self.verify(price, gain[0], v, greedy)
        ans = Support(price, gain[0], point, v, greedy, weights)
        self.supports[price] = ans
        return ans

    def flow(self, rows, weights):
        incoming = [Q(0)]*len(rows)
        check(len(weights) == len(rows) and min(weights) >= 0, 'invalid frequencies')
        for w, r in zip(weights, rows):
            for j, p in r.to.items():
                incoming[j] += w*p
        check(all(w*self.z == v for w, v in zip(weights, incoming)), 'unbalanced flow')
        check(sum(w*r.time for w, r in zip(weights, rows)) == 1, 'wrong hold mass')
        return (sum(w*r.sends for w, r in zip(weights, rows))/self.b,
                sum(w*r.dead for w, r in zip(weights, rows)))

    def verify(self, price, gain, bias, policy=None):
        """Separate timed backward recursion. No prefix compression or tie rules."""
        check(len(bias) == len(self.states) and bias[0] == 0, 'invalid bias')
        unit = lcm(price.denominator*self.b, gain.denominator, *(x.denominator for x in bias))
        v = [int(x*unit) for x in bias]
        z, p, g = self.z, int(self.z*self.s), int(unit*gain)
        reward = int(unit*price/self.b)*z
        # Sum the *stopped* disagreement branches directly on original masks.
        first = {}
        for a in subsets(self.full):
            first[a] = sum(self.law[w, a ^ w]*v[self.idx[w, a ^ w]] for w in subsets(a))
        late = {}
        for f, c in self.states:
            for d in subsets(self.full ^ f ^ c):
                late[f, c, d] = sum(self.law[f | w, c | (d ^ w)]*v[self.idx[f | w, c | (d ^ w)]]
                                    for w in subsets(d) if w)
        for i, (f, l) in enumerate(self.states):
            for a, dead, live in self.probes[i]:
                check(v[i]*z >= v[dead]*(z-p)+v[live]*p, ('probe', i, a))
            options = self.opts[l]
            tail = {c: self.law[f, c]*v[self.idx[f, c]] for c in subsets(l)}
            choices = {c: [(c | a, reward*a.bit_count()+late[f, c, a & ~c])
                           for a in options] for c in tail}
            for _ in range(self.b-1):
                tail = {c: max(cost+tail[j] for j, cost in opts) for c, opts in choices.items()}
            top = max(reward*a.bit_count()+first[f | a]-self.law[f, a]*v[self.idx[f, a]]
                      +tail[a] for a in options)
            check(top <= (g+v[i]+unit*f.bit_count())*z, ('hold', i))
            if policy is None:
                continue
            tr = policy[i]
            row = self.row(i, tr)
            expected = sum(w*v[j] for j, w in row.to.items())
            check(v[i]*z == reward*row.sends-(unit*row.dead+g*row.time)*z+expected,
                  ('row slack', i))
            if row.time:
                union = 0
                for a in tr:
                    union |= a
                j = self.idx[f, union]
                check(v[i] == v[j] and tr == policy[j], ('silent return', i, j))

    def frontier(self):
        price = (1-self.s)/self.s
        top = self.support(price)
        while top.point[0] != self.capacity:
            price *= 2
            top = self.support(price)
        # Insert a genuine exposed point whenever a chord is not supporting.
        points = [(Q(0), Q(0)), top.point]
        i = 0
        while i+1 < len(points):
            a, b = points[i:i+2]
            p = slope(a, b)
            s = self.support(p)
            gap = s.gain-(p*a[0]-a[1])
            check(gap >= 0, 'chord above support')
            if gap:
                check(a[0] < s.point[0] < b[0], 'split outside chord')
                points.insert(i+1, s.point)
            else:
                i += 1
        corners = []
        for point in points:
            while len(corners) > 1 and slope(*corners[-2:]) == slope(corners[-1], point):
                corners.pop()
            corners.append(point)
        edges = [self.support(slope(a, b)) for a, b in zip(corners, corners[1:])]
        check(all(a.slope < b.slope for a, b in zip(edges, edges[1:])), 'unordered normals')
        for a, b, edge in zip(corners, corners[1:], edges):
            check(edge.slope*a[0]-a[1] == edge.gain == edge.slope*b[0]-b[1], 'edge')
        vertices = [dict(costs(*corners[0]), rule='silence')]
        for j, point in enumerate(corners[1:], 1):
            p = ((edges[j-1].slope+edges[j].slope)/2 if j < len(edges)
                 else max(price, edges[-1].slope+1))
            witness = self.support(p)
            check(witness.point == point, 'wrong exposed corner')
            vertices.append(dict(costs(*point), rule='table', exposing_slope=p, gain=witness.gain,
                                 bias=witness.value, probe_or_hold=witness.actions,
                                 occupation=witness.weights))
        return vertices, [dict(slope=e.slope, gain=e.gain, bias=e.value) for e in edges]

    def report(self, floor=None, summary=False):
        if floor is not None:
            floor = Q(floor)
            if floor < 0:
                raise ValueError('floor must be nonnegative')
        out = dict(graph=self.graph, slots=self.b, live=self.s, capacity=self.capacity, status='pass')
        if floor is not None and floor > self.capacity:
            return dict(out, floor=floor, status='infeasible')
        vertices, edges = self.frontier()
        if floor is not None:
            out['answer'] = interpolate(vertices, edges, floor)
        if summary:
            vertices = [costs(v['y'], v['f']) for v in vertices]
            edges = [dict(slope=e['slope'], gain=e['gain']) for e in edges]
        else:
            out.update(state_order=self.states, assignments=self.menu)
        return dict(out, vertices=vertices, edges=edges)


def interpolate(vertices, edges, floor):
    for i, (a, b, e) in enumerate(zip(vertices, vertices[1:], edges)):
        if a['y'] <= floor <= b['y']:
            p = (floor-a['y'])/(b['y']-a['y'])
            f = a['f']+p*(b['f']-a['f'])
            check(0 <= p <= 1 and f == e['slope']*floor-e['gain'], 'interpolation')
            result = costs(floor, f)
            return dict(result, floor=floor, left=i, right=i+1, right_probability=p,
                        slope=e['slope'], gain=e['gain'])
    raise ValueError('floor outside boundary')


def validate(data):
    """Verify a JSON certificate without calling the solver or its optimizer."""
    problem = Graph(data['graph'], data['slots'], Q(data['live']))
    cap = problem.capacity
    check(Q(data['capacity']) == cap, 'wrong capacity')
    if data['status'] == 'infeasible':
        check(Q(data['floor']) > cap, 'feasible floor')
        return dict(status='pass', capacity=cap)
    check(data['status'] == 'pass', 'missing certificate')
    check(list(map(tuple, data['state_order'])) == problem.states, 'state order')
    check({int(k): tuple(v) for k, v in data['assignments'].items()} == problem.menu,
          'assignment table')
    vertices, edges = data['vertices'], data['edges']
    check(len(vertices) == len(edges)+1 and bool(edges), 'wrong edge count')
    points = [(Q(v['y']), Q(v['f'])) for v in vertices]
    check(points[0] == (0, 0) and points[-1][0] == cap, 'endpoints')
    check(vertices[0]['rule'] == 'silence' and 'probe_or_hold' not in vertices[0],
          'wrong initial rule')
    slopes = [Q(e['slope']) for e in edges]
    check(slopes[0] >= 0 and all(a < b for a, b in zip(slopes, slopes[1:])), 'edge order')
    for a, b, p, e in zip(points, points[1:], slopes, edges):
        g = Q(e['gain'])
        check(a[0] < b[0] and p*a[0]-a[1] == g == p*b[0]-b[1], 'supporting line')
        problem.verify(p, g, tuple(map(Q, e['bias'])))
    for i, (v, point) in enumerate(zip(vertices, points)):
        for k, x in costs(*point).items():
            check((Q(v[k]) if v[k] is not None else None) == x, 'vertex cost')
        if i:
            p, g = Q(v['exposing_slope']), Q(v['gain'])
            check(p > slopes[i-1] and (i == len(edges) or p < slopes[i]), 'exposing slope')
            check(v['rule'] == 'table' and g == p*point[0]-point[1], 'vertex value')
            act = tuple(a if isinstance(a, int) else tuple(a) for a in v['probe_or_hold'])
            check(len(act) == len(problem.states), 'missing actions')
            problem.verify(p, g, tuple(map(Q, v['bias'])), act)
            rows = [problem.row(j, a) for j, a in enumerate(act)]
            check(problem.flow(rows, tuple(map(Q, v['occupation']))) == point, 'vertex rates')
    if 'answer' in data:
        ans = data['answer']
        calc = interpolate([costs(*x) for x in points],
                           [dict(slope=p, gain=Q(e['gain'])) for p, e in zip(slopes, edges)],
                           Q(ans['floor']))
        check({k: Q(v) if v is not None else v for k, v in ans.items()} == calc, 'floor')
    return dict(status='pass', capacity=cap, states=len(problem.states), edges=len(edges))


class Sender:
    """Online queue controller. Pass the occupied mask just before each slot."""
    def __init__(self, report, vertex, redraw):
        from math import isqrt
        r = Q(redraw)
        if not 0 < r <= 1:
            raise ValueError('redraw probability outside (0, 1]')
        self.b = report['slots']
        self.assign = {int(k): tuple(v) for k, v in report['assignments'].items()}
        self.labels = sorted(a for a in self.assign if a.bit_count() == 1)
        self.states = {tuple(x): i for i, x in enumerate(report['state_order'])}
        self.actions = report['vertices'][vertex]['probe_or_hold'] if vertex else None
        self.chunk_slots = self.b*(1+isqrt((r.denominator**3-1)//r.numerator**3))
        self.t = 0

    @classmethod
    def at_floor(cls, report, redraw, rng):
        ans = report['answer']
        p = Q(ans['right_probability'])
        side = 'right' if rng.randrange(p.denominator) < p.numerator else 'left'
        return cls(report, ans[side], redraw)

    def send(self, resident):
        if self.actions is None:
            return self.assign[0]
        slot = self.t % self.b
        if self.t % self.chunk_slots == 0:
            self.hold, self.scan, self.seen = None, 0, 0
        elif self.hold is not None:
            if resident != self.before:
                # Every test through the first disagreement is already in seen.
                self.hold = None
        elif self.before & ~resident:
            # A resident cleared while scanning or probing. Restart safely.
            self.scan, self.seen = 0, 0
        if self.scan < len(self.labels):
            a = self.labels[self.scan] & ~resident
            self.scan += 1
        else:
            a = 0
            if self.hold is None:
                action = self.actions[self.states[resident, self.seen & ~resident]]
                if isinstance(action, int):
                    a = action
                elif slot == 0:
                    self.hold = action
            if self.hold is not None:
                if slot == 0:
                    self.seen = 0
                a = self.hold[min(slot, len(self.hold)-1)]
        check(not a & resident, 'send to occupied relay')
        self.before = resident
        self.seen |= resident | a
        self.t += 1
        return self.assign[a]


def checks():
    """Calibration targets and an asymmetric comparison. No solver dependencies."""
    from random import Random
    reports = []
    for graph, y, price in [((3, 6), Q(5, 4), Q(1083, 355)),
                            ((7, 7), Q(5, 4), Q(1083, 355)),
                            ((15, 15), Q(3, 2), Q(332375, 107586))]:
        report = Graph(graph, 10).report(y)
        check(report['answer']['price'] == price, 'complete menu price')
        reports.append(validate(json.loads(json.dumps(report, default=str))) |
                       dict(graph=graph, price=price))
    sparse = Graph((0, 1, 8), 2, Q(2, 3))
    check(sparse.report(0)['answer']['price'] is None, 'zero floor')
    check(sparse.report(2)['status'] == 'infeasible', 'capacity')
    tri = Graph((3, 6), 10)
    policy = tuple((l & -l,) for f, l in tri.states)
    rows = [tri.row(i, a) for i, a in enumerate(policy)]
    check(len(list(classes(rows))) == 4, 'disjoint policy classes')
    gains, _ = tri.evaluate(policy)
    check(set(gains) == {(0, 0), (Q(1, 2), Q(1, 2))}, 'class gains')
    for graph, expected in [((3, 13), Q(7490071, 12796000)), ((7, 11), Q(4457, 7168))]:
        check(Graph(graph, 10).support(Q(3, 2)).gain == expected, 'asymmetric support')

    old, new = (3, 12, 5), (3, 12, 21)
    cap = Q(31, 16)
    check(set(assignments(old)) == set(range(15)), 'deletion is uniform')
    small = Graph(old, 10).report(cap, True)
    g = Graph(new, 10)
    large = g.report(cap)
    replay = validate(json.loads(json.dumps(large, default=str)))
    p = Q(63, 50)
    opt = g.support(p)
    slack = -(opt.value[g.idx[16, 0]]+opt.value[g.idx[0, 16]])/2
    check(slack == Q(178219467067, 1549223643750), 'first probe penalty')
    check(opt.gain == Q(1069, 2400) and opt.point == (cap, Q(479, 240)), 'ten-slot line')
    check(large['capacity'] == Q(71, 32) and len(large['vertices']) == 8, 'ten-slot hull')
    check(large['edges'][2]['slope'] == Q(12349, 8889), 'first new slope')
    check(small['vertices'] == [costs(v['y'], v['f']) for v in large['vertices'][:3]],
          'common domain')
    # Stress the controller on frequent changes, including during scans.
    rng = Random(463)
    slots = 0
    for vertex in range(len(large['vertices'])):
        sender = Sender(large, vertex, Q(1, 5))
        resident = 0
        for i in range(1000):
            if i % 10 == 0 and (i == 0 or rng.randrange(5) == 0):
                down = rng.randrange(32)
            sends = sender.send(resident)
            a = sum(sends)
            check(not (a & resident) and len(sends) == len(new)
                  and a.bit_count() == sum(bool(x) for x in sends)
                  and all(not (x & ~m) and x.bit_count() <= 1 for x, m in zip(sends, new)),
                  'illegal queue action')
            resident = (resident | a) & down
            slots += 1

    last = Graph(new, 17).support(Q(17, 15))
    check(last.gain == Q(1, 5), 'seventeen-slot line')
    old18 = Graph(old, 18).report(cap, True)
    h = Graph(new, 18)
    new18 = h.report(cap, True)
    exposed = h.support(p)
    i, j = h.idx[16, 15], h.idx[16, 14]
    check(exposed.point == (Q(31021009, 14392368), Q(18004763, 7995760))
          and exposed.gain == Q(37099433, 79957600), 'eighteen-slot point')
    check(exposed.actions[i] == exposed.actions[j] == (10, 14)
          and exposed.value[i] == exposed.value[j] == Q(535994149, 239872800)
          and exposed.weights[i] == Q(901, 2398728), 'silent branch')
    row = h.row(i, exposed.actions[i])
    mean = sum(w*exposed.value[k] for k, w in row.to.items()) / h.z
    check(row.sends == 53 and row.dead == 1 and mean == -Q(69071, 5996820)
          and row.to[j] == row.to[h.idx[20, 10]] == 2
          and sorted(row.to.values()) == [2, 2]+[4]*7, 'disagreeing batch')
    witness = dict(point=exposed.point, slope=p, gain=exposed.gain, state=h.states[i],
                   path=exposed.actions[i], trimmed=h.states[j], weight=exposed.weights[i],
                   bias=exposed.value[i], fresh_mean=mean)
    previous = Q(8719, 4608)
    first = Q(1243739985531858, 1088420821167431)
    check(old18['vertices'][:-1] == new18['vertices'][:5]
          and old18['vertices'][-2]['y'] == previous, 'common eighteen-slot hull')
    check(old18['edges'][-1]['slope'] == Q(6, 5) > first == new18['edges'][4]['slope']
          and new18['vertices'][5]['y'] > cap, 'first strict improvement')
    saved = old18['answer']['f']-new18['answer']['f']
    check(saved == Q(1357738017982643, 522441994160366880) == (cap-previous)*(Q(6, 5)-first),
          'saving at deletion capacity')
    return dict(status='pass', benchmarks=reports, replay=replay, controller_slots=slots,
                ten_slots=dict(graph=new, slope=p, gain=opt.gain, point=opt.point,
                               first_E_slack=slack, deletion=small, full=g.report(cap, True)),
                seventeen_slots=dict(slope=last.slope, gain=last.gain),
                eighteen_slots=dict(common_until=previous, slope=first, saving=saved, sample=witness,
                                    answer=new18['answer'], deletion=old18['answer']))


def rational(x):
    try:
        return Q(x)
    except (ValueError, ZeroDivisionError) as exc:
        raise argparse.ArgumentTypeError('expected a rational number') from exc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--graph', type=lambda x: int(x, 0), nargs='+', help='one mask per source')
    parser.add_argument('--slots', type=int, help='slots per epoch')
    parser.add_argument('--live', type=rational, default=Q(1, 2))
    parser.add_argument('--floor', type=rational)
    parser.add_argument('--summary', action='store_true', help='omit proof and policy tables')
    parser.add_argument('--verify', metavar='JSON', help='check a full report without solving')
    if len(sys.argv) == 1:
        result = checks()
    else:
        args = parser.parse_args()
        try:
            if args.verify:
                with open(args.verify, encoding='utf8') as src:
                    result = validate(json.load(src))
            elif args.graph and args.slots is not None:
                result = Graph(args.graph, args.slots, args.live).report(args.floor, args.summary)
            else:
                parser.error('provide --graph and --slots, or --verify')
        except (ValueError, KeyError, TypeError, IndexError, ArithmeticError, OSError) as exc:
            parser.error(str(exc))
    print(json.dumps(result, indent=2, sort_keys=True, default=str))


if __name__ == '__main__':
    main()

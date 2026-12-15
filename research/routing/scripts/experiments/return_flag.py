"""An independent flagged Bellman optimizer and guaranteed bounds for hidden changes."""
import argparse
from fractions import Fraction as Q
from math import ceil
import json
from return_frontier import Graph, Row, classes, check, subsets, interpolate, costs


class Announced(Graph):
    """After the first batch, a receiver learns whether a draw occurred."""

    def row(self, i, action):
        if isinstance(action, int):
            return super().row(i, action)
        if (i, action) not in self.rows:
            f, live = self.states[i]
            a, b = action[0], action[-1]
            check(a in self.opts[live] and b in self.opts[live] and not a & ~b, 'nested action')
            to = dict(self.reveal[0, 0, f | a])
            sends = a.bit_count() + (self.b-1)*b.bit_count()
            self.rows[i, action] = Row(1, sends, f.bit_count(), to)
        return self.rows[i, action]

    def holds(self, f, l):
        for a in self.opts[l]:
            b = max((x for x in self.opts[l] if not a & ~x), key=lambda x: (x.bit_count(), x))
            yield (a,) if a == b else (a, b)

    def maximize(self, price, gain, bias):
        greedy, strict = [], []
        for i, (f, l) in enumerate(self.states):
            def key(act):
                row = self.row(i, act)
                g = sum(gain[j]*w for j, w in row.to.items())
                v = sum(bias[j]*w for j, w in row.to.items())
                if row.time:
                    v += self.z*(price*row.sends/self.b-row.dead)-g
                return g, v, row.time, act
            options = list(self.holds(f, l))+[a for a, _, _ in self.probes[i]]
            g, v, _, act = max(map(key, options))
            check((g, v) >= (gain[i]*self.z, bias[i]*self.z), 'missed greedy action')
            greedy.append(act)
            strict.append((g, v) > (gain[i]*self.z, bias[i]*self.z))
        return tuple(greedy), strict

    def verify(self, price, gain, bias, policy=None):
        """Check every opening, even if the opener and best later action differ."""
        s, q = self.s, 1-self.s
        c = q/s
        check(bias[0] == 0, 'normalization')
        avg = {t: sum(self.law[t ^ l, l]*bias[self.idx[t ^ l, l]]
                      for l in subsets(t))/self.z for t in subsets(self.full)}
        for i, (f, l) in enumerate(self.states):
            v = bias[i]
            check(v >= -(price+1/s)*f.bit_count(), 'bias floor')
            for _, dead, live in self.probes[i]:
                check(bias[dead] <= v <= bias[live] <= bias[dead]+price+1/s, 'influence')
                check(0 <= v-s*bias[live]-q*bias[dead] <= c, 'probe cost')
            rank = self.best[l].bit_count()
            for a in self.opts[l]:
                high = price*(a.bit_count()+(self.b-1)*rank)/self.b
                check(gain+v >= high-f.bit_count()+avg[f | a], 'announced bound')
            act = policy[i]
            row = self.row(i, act)
            mean = sum(w*bias[j] for j, w in row.to.items())/self.z
            check(v+row.time*gain == price*row.sends/self.b-row.dead+mean, 'tight choice')
            if row.time:
                j = self.idx[f, act[-1]]
                check(bias[j] == v and act == policy[j], 'trim to final basis')
                check(gain <= (price+c)*(f | l).bit_count(), 'minimum marks')
                if price > self.b*c:
                    check(len(act) == 1, 'delay beyond cutoff')

    def shadow(self, price):
        """Run the same opening without any flag, charging the entire second batch."""
        supp = self.support(price)
        price, g, v = supp.slope, supp.gain, supp.value
        s, q = self.s, 1-self.s
        c = q/s
        rank = self.best[self.full].bit_count()
        k = ceil(g/(price+c))
        physical = Graph(self.graph, self.b, s)
        rows, slack = [], []
        for i, act in enumerate(supp.actions):
            f, l = self.states[i]
            row = physical.row(i, act)
            rows.append(row)
            slack.append(v[i]+row.time*g-price*row.sends/self.b+row.dead
                         -sum(w*v[j] for j, w in row.to.items())/self.z)
            bound = (c*q**f.bit_count()*s**act[0].bit_count()*(act[-1] ^ act[0]).bit_count()
                     if row.time else 0)
            check(0 <= slack[-1] <= bound, 'batch cost')
        out = []
        for group in classes(rows):
            mu = physical.occupation(rows, group)
            y, failures = physical.flow(rows, [mu.get(i, 0) for i in range(len(rows))])
            loss = sum(w*slack[i] for i, w in mu.items())
            check(loss == g-price*y+failures, 'stationary residual')
            x = z = 0
            for i, w in mu.items():
                if rows[i].time:
                    f, l = self.states[i]
                    x += w*q**f.bit_count()
                    z += w*q**f.bit_count()*l.bit_count()
            check(x+q*z <= 1 and x <= (1-s*q)**k, 'tree means')
            check(loss <= c*min(z, rank*x), 'class bound')
            out.append(dict(**costs(y, failures), gap=loss, weighted_live=z, silence_bound=x))
        if price >= self.b*c:
            # At equality some tied flagged schedules can delay. Full openers
            # can be chosen without delay even then.
            for i, (f, l) in enumerate(self.states):
                if rows[i].time:
                    b = supp.actions[i][-1]
                    row = physical.row(i, (b,))
                    avg = sum(v[j]*w for j, w in row.to.items())/self.z
                    check(g+v[i] == price*b.bit_count()-f.bit_count()+avg, 'fill opening')
        if price > c*max(self.b, 1+1/s):
            check(all(t['y'] == self.capacity and not t['gap'] for t in out), 'endpoint')
        return dict(slope=price, announced=g, minimum_tests=k,
                    guaranteed_gap=min(1/s, c*rank*(1-s*q)**k), classes=out)

    def compare(self, floor):
        check(0 < floor <= self.capacity, 'positive feasible floor required')
        vertices, edges = self.frontier()
        s = self.s
        c = (1-s)/s
        rank = self.best[self.full].bit_count()
        answer = interpolate(vertices, edges, floor)
        x = answer['price']
        # A hidden supporting slope at the requested rate is >= x-2.
        p = max(c, x-2)
        k = ceil(rank*(s*p-(1-s))/(p+c))
        extra = min(1/s, c*rank*(1-s*(1-s))**k)
        endpoint = vertices[-1]
        chord = 2+c
        if floor > rank*s:
            t = (floor-rank*s)/(self.capacity-rank*s)
            chord = 2+((1-t)*(1-s)*rank+t*endpoint['f'])/floor
        upper = min(chord, x+extra/floor)
        if answer['slope'] >= self.b*c:
            # A slope tie at the threshold need not certify the entire face.
            if answer['slope'] > self.b*c:
                upper = x
        check(x <= upper, 'reversed interval')
        return dict(capacity=self.capacity, announced_price=x, hidden_lower=x,
                    hidden_upper=upper, floor=floor, endpoint_price=endpoint['price'],
                    exact=x == upper, endpoint_cutoff=c*max(self.b, 1+1/s))


def tests():
    out = []
    for graph, b, s, price in [
            ((7, 7), 10, Q(1, 2), Q(63, 50)),
            ((3, 13), 10, Q(1, 2), Q(3, 2)),
            ((3, 12, 21), 18, Q(1, 2), Q(63, 50)),
            ((5, 3), 4, Q(1, 3), Q(5, 2)),
            ((15, 15), 17, Q(2, 3), Q(4, 5)),
            ((3, 6), 3, Q(9, 10), Q(1, 3)),
            ((1, 2, 4), 8, Q(1, 4), Q(4))]:
        a = Announced(graph, b, s)
        h = Graph(graph, b, s)
        c = (1-s)/s
        cutoff = c*max(b, 1+1/s)
        vals = []
        for p in (price, b*c, cutoff+1):
            z = a.shadow(p)
            g = h.support(p).gain
            gap = z['announced']-g
            check(0 <= gap <= min(t['gap'] for t in z['classes']), 'support sandwich')
            check(gap <= z['guaranteed_gap'] and (not gap or p < b*c), 'gap bound')
            vals.append(gap)
        if graph == (7, 7):
            check(vals[0] == Q(131, 500)-Q(67, 256), 'three-label gap')
        if len(h.states) <= 81:
            vertices, edges = h.frontier()
            for v in vertices[1:]:
                bounds = a.compare(v['y'])
                check(bounds['hidden_lower'] <= v['price'] <= bounds['hidden_upper'], 'price')
            check(bounds['exact'], 'capacity price')
        out.append(dict(graph=graph, slots=b, s=s, gaps=vals))
    return dict(status='pass', checks=out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--graph', type=int, nargs='+')
    parser.add_argument('--slots', type=int)
    parser.add_argument('--live', type=Q, default=Q(1, 2))
    parser.add_argument('--floor', type=Q)
    parser.add_argument('--slope', type=Q)
    args = parser.parse_args()
    if args.graph is None and args.slots is args.floor is args.slope is None:
        report = tests()
    else:
        if not args.graph or args.slots is None or (args.slope is None and args.floor is None):
            parser.error('specify graph, slots and a floor or slope')
        try:
            a = Announced(args.graph, args.slots, args.live)
            report = {}
            if args.floor is not None:
                report['bounds'] = a.compare(args.floor)
            if args.slope is not None:
                report['rule'] = a.shadow(args.slope)
        except (ArithmeticError, ValueError) as err:
            parser.error(str(err))
    print(json.dumps(report, indent=2, sort_keys=True, default=str))


if __name__ == '__main__':
    main()

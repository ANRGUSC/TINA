"""Independent checks for tree-oracle.md. Python 3.10+, no project imports."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random
import json


# A second packet implementation. Packets carry (birth frame, attempts left).
# For simultaneous broadcasts with one frame of latency the cache can be updated
# at the end of each frame, as the source has already finished its turn.
class Radio:
    def __init__(self, tree, burst=False, tie=0, narrow=False):
        self.tree, self.tie, self.parent = tree, tie, tie
        self.K, self.R, self.V, self.period = (4, 3, 1, 4) if burst else (16, 30, 2, 8)
        self.W, self.gain, self.retain = (3, 5, False) if burst else (5, 1, True)
        self.failure = 10 if narrow else 50
        if narrow:
            self.K, self.V, self.period, self.W, self.retain = 2, 1, 2, 1, False
        self.q = [(), (), ()]
        self.e = [10]*4
        self.words = [()]*4
        self.report = [10 if tree else 0]*2
        self.quality = [250, 250]
        self.spans = [(), ()]
        self.delays = ()
        self.air = self.cap = self.tail = 0
        self.last = -1

    def copy(self):
        x = Radio.__new__(Radio)
        x.__dict__ = {k: v.copy() if isinstance(v, list) else v
                      for k, v in vars(self).items()}
        return x

    def adjust(self, old, sample):
        return old + self.gain*(sample-old)//10

    def hear(self, i, ok, value=None):
        self.air += 1
        self.spans[i] += (ok,)
        if ok:
            if value is None:
                value = self.e[i+2] if self.tree else len(self.q[i+1])
            self.report[i] = value
            bits = self.spans[i]
            if len(bits) >= 3:
                q = self.adjust(self.quality[i], 250*sum(bits)//len(bits))
                self.quality[i] = q
                self.e[i] = self.adjust(self.e[i], 65535 if q < 10 else 2500//q)
                self.spans[i] = ()

    def admit(self, j, t):
        if len(self.q[j]) < self.K:
            self.q[j] += ((t, self.R),)
        else:
            self.tail += 1

    def route(self, inclusive=False):
        if not self.q[0]:
            return None
        if self.tree:
            a = self.parent
            gap = self.e[a]+self.report[a]-self.e[1-a]-self.report[1-a]
            if gap > 15 or (gap == 15 and inclusive):
                self.parent = 1-a
                self.words[1-a] = ()
            return self.parent
        weight = [Q(10*(len(self.q[0])-self.report[i]), self.e[i])-self.V for i in (0, 1)]
        if max(weight) > 0:
            return self.tie if weight[0] == weight[1] else weight.index(max(weight))
        return None

    def exit_ready(self, i):
        q = len(self.q[i+1])
        return q and (self.tree or 10*q > self.V*self.e[i+2])

    def send(self, t, i, ok, direct=False):
        self.last = t
        self.air += 1
        self.words[i] += (ok,)
        seq = self.words[i]
        if len(seq) >= self.W:
            sample = 10*len(seq)//max(1, sum(seq))
            if not any(seq) and not self.retain:
                sample = self.failure
            self.e[i] = self.adjust(self.e[i], sample)
            if any(seq) or not self.retain:
                self.words[i] = ()
        j = max(0, i-1)
        (born, budget), *rest = self.q[j]
        self.q[j] = tuple(rest)
        if ok and (j or direct):
            self.delays += (t-born+1,)
        elif ok:
            self.admit(i+1, born)
        elif budget == 1:
            self.cap += 1
        else:
            self.q[j] = ((born, budget-1),) + self.q[j]

    def counts(self):
        return (len(self.delays), self.air, sum(self.delays), self.tail, self.cap,
                sum(map(len, self.q)))


def short_tapes():
    def replay(k, working, actions):
        x = Radio(True)
        x.K = k
        for t, (good, decision) in enumerate(zip(working, actions)):
            x.admit(0, t)
            if decision != '-':
                x.send(t, int(decision == 'B'), int(good == decision), True)
        for t in range(5, 5+len(x.q[0])):
            x.send(t, 1, 1, True)
        return x.tail, len(x.delays), x.air

    old = []
    for k, working, action in ((2, 'BBBBB', 'ABBBB'), (5, 'BBBBB', 'ABBBB'),
                               (2, 'BBBBB', 'AAAAA'), (2, '-----', 'A----'),
                               (2, 'BAAAA', 'ABBBB')):
        old.append((replay(k, working, 'AAAAA'), replay(k, working, action)))
    assert old == [((3, 2, 7), (0, 5, 6)), ((0, 5, 10), (0, 5, 6)),
                   ((3, 2, 7), (3, 2, 7)), ((3, 2, 7), (3, 2, 3)),
                   ((0, 5, 6), (3, 2, 7))]
    paths = []
    for tree, legacy, retain in ((True, True, False), (False, True, False),
                                 (True, False, True), (True, False, False)):
        x = Radio(tree)
        x.retain = retain
        if legacy:
            x.K, x.W, x.e[1] = 3, 1, 12
        path = ''
        for t in range(7 if legacy else 9):
            if legacy or t == 0:
                x.admit(0, t)
            i = x.route(inclusive=legacy)
            path += '-' if i is None else 'AB'[i]
            if i is not None:
                x.send(t, i, i, True)
        if legacy:
            assert x.tail == (4 if tree else 1) and len(x.q[0]) == 2
        paths.append(path)
    assert paths == ['AAAAAAB', '--ABBBB', 'AAAAAAAAB', 'AAAAAAAAA']
    x = Radio(True)
    x.W, x.R, x.gain, x.retain = 1, 2, 10, False
    for t in range(5):
        if t == 4:
            x.hear(0, 1, message)
        if t in (0, 4):
            x.admit(0, t)
            x.send(t, x.route(), 1)
        if t == 0:
            x.hear(0, 0)
        elif t == 2:
            message = x.e[2]  # Account for this beacon on receipt.
        elif x.q[1]:
            x.send(t, 2, 0)
        if x.q[2]:
            x.send(t, 3, 1)
    assert message == 50 and x.counts() == (1, 7, 1, 0, 1, 0)
    return dict(original=old, direct=paths, late_report=x.counts())


def anchors(r, first=1):
    totals = [[0]*6 for _ in range(2)]
    delays = [[], []]
    last = -1
    offers = 0
    for seed in range(first, first+12):
        rules = [Radio(tree, tie=seed % 2) for tree in (True, False)]
        flags, bits, arrivals, data, reverse = [
            Random(f"tree/{seed}/{key}").random
            for key in ("flags", "bits", "offers", "data", "reverse")]
        p = [0]*4
        for t in range(2048):
            for i, (lo, hi) in enumerate(((.85, .98),)*2+((.02, .98),)*2):
                redraw, high = flags() < r, bits() < .5
                if redraw or t == 0:
                    p[i] = hi if high else lo
            offered = arrivals() < .95
            offers += offered
            coin = [data() < p[i] for i in range(4)]
            back = [reverse() < p[i] for i in (0, 1)]
            for x in rules:
                if offered:
                    x.admit(0, t)
                edge = x.route()
                if edge is not None:
                    x.send(t, edge, coin[edge])
                for i in (0, 1):
                    if t % 8 == 7:
                        if t == 2047 and r == .125 and not x.tree:
                            # Check cached and in-flight reports separately.
                            q = len(x.q[i+1])
                            assert min(x.report[i], q) >= 14 and 10*q <= 2*x.e[i+2]
                        x.hear(i, back[i])
                    elif x.exit_ready(i):
                        x.send(t, i+2, coin[i+2])
        (a, b), (c, d) = (x.counts()[:2] for x in rules)
        assert (a-c)*(1-2*r) > 0 and (a*d-b*c)*(1-2*r) > 0
        last = max(last, rules[1].last)
        for i, x in enumerate(rules):
            totals[i] = [u+v for u, v in zip(totals[i], x.counts())]
            delays[i].extend(x.delays)
    for v, ds in zip(totals, delays):
        assert offers == v[0]+sum(v[3:])
        v.append(sorted(ds)[(19*len(ds)-1)//20])
    expected = ([[11890, 55617, 540417, 11068, 82, 353, 89],
                 [1012, 9650, 28279, 21828, 0, 553, 58]] if r == .125 else
                [[11039, 52846, 533190, 11993, 0, 361, 63],
                 [20456, 70211, 831017, 2514, 0, 423, 58]])
    if first == 101:
        expected = ([[11702, 55210, 528456, 11251, 82, 337, 92],
                     [1061, 9848, 31987, 21744, 0, 567, 65]] if r == .125 else
                    [[11057, 52755, 533876, 11964, 0, 351, 62],
                     [21124, 71919, 831161, 1830, 0, 418, 55]])
    assert offers == (23393 if first == 1 else 23372) and totals == expected
    if r == .125:
        assert last == (381 if first == 1 else 426)
    return dict(offers=offers, tree=totals[0], local=totals[1], last_queue_data=last)


# Branch on the three current turns. Mask m stores AD high in bit 0 and BD in bit 1.
# A skipped turn still contributes its denominator. No counterfactual outcome is read.
def children(x, t):
    for _ in range(1+(t == 0)):
        x.admit(0, t)
    i = x.route()
    for first in ((0, 1) if i is not None else (None,)):
        y = x.copy()
        if first is not None:
            y.send(t, i, first)
        base = [50 if first is None else 49 if first else 1]*4
        control = t == 3
        options = [(0, 1) if control or y.exit_ready(j) else (None,) for j in (0, 1)]
        for pair in product(*options):
            z = y.copy()
            weights = base.copy()
            for j, ok in enumerate(pair):
                if control:
                    z.hear(j, ok)
                    weights = [v*(24 if ok else 1) for v in weights]
                elif ok is None:
                    weights = [v*20 for v in weights]
                else:
                    z.send(t, j+2, ok)
                    for m in range(4):
                        p = 19 if m & (1 << j) else (1, 16)[j]
                        weights[m] *= p if ok else 20-p
            yield z, weights


def propagate(rows, common):
    # Count ACTUAL state changes. For independent clocks flip either bit with r/2.
    # For a common clock go to one of three other pairs with total probability 3r/4.
    n = len(rows[0]) + (1 if common else 2)
    out = [[0]*n for _ in range(4)]
    for old, new in product(range(4), repeat=2):
        shift = int(old != new) if common else (old ^ new).bit_count()
        for i, value in enumerate(rows[old]):
            out[new][i+shift] += value
    return out


def expand(counts, common):
    # Coefficients of r^i for sum_j count_j (r/c)^j (1-a*r)^(m-j) / scale.
    scale = 4*50**7*20**12*25**2
    c, a = (4, Q(3, 4)) if common else (2, Q(1, 2))
    m = len(counts)-1
    return [sum(Q(counts[j], scale*c**j)*comb(m-j, i-j)*(-a)**(i-j)
                for j in range(i+1)) for i in range(m+1)]


def burst(tree):
    totals = [[[0]*n for _ in range(8)] for n in (13, 7)]
    leaves = 0

    def visit(x, t, masses):
        nonlocal leaves
        if t == 7:
            leaves += 1
            obs = x.counts()+(int(not x.delays), 1)
            assert obs[0]+sum(obs[3:6]) == 8
            for clock, rows in enumerate(masses):
                for k, mass in enumerate(map(sum, zip(*rows))):
                    for b, value in enumerate(obs):
                        totals[clock][b][k] += mass*value
            return
        if t:
            masses = [propagate(rows, i) for i, rows in enumerate(masses)]
        for y, w in children(x, t):
            visit(y, t+1, [[[v*w[m] for v in row] for m, row in enumerate(rows)]
                           for rows in masses])

    visit(Radio(tree, burst=True), 0, [[[1]]*4]*2)
    assert leaves == (17700 if tree else 4563)
    a, b = [[expand(u, common) for u in values] for common, values in enumerate(totals)]
    assert a[-1] == [1]+[0]*12 and b[-1] == [1]+[0]*6
    assert a[:6] == [v+[0]*6 for v in b[:6]]
    gap = sum((v-u)/2**i for i, (u, v) in enumerate(zip(a[6], b[6]+[0]*6)))
    assert gap == (Q(32978076279601774419, 1280000000000000000000000) if tree
                   else Q(7577179491987, 6400000000000000000))
    return b[:6], dict(leaves=leaves, extra_probability_of_zero_at_half=gap)


def crossover():
    def cross(a, b, c, d):
        out = [Q(0)]*(len(a)+len(b)-1)
        for i, j in product(range(len(a)), range(len(b))):
            out[i+j] += a[i]*b[j]-c[i]*d[j]
        while not out[-1]:
            out.pop()
        return out

    t, tree = burst(True)
    q, queue = burst(False)
    polys = [[a-b for a, b in zip(t[0], q[0])]]
    polys += [cross(t[0], q[i], q[0], t[i]) for i in (1, 2)]
    assert [len(p)-1 for p in polys] == [6, 10, 11]
    results = {}
    for label, poly, k in zip(('delivery', 'price', 'delay'), polys, (58962115, 32370065, None)):
        # Positive y maps to 0 < r = y/(1+y) < 1. Descartes counts possible roots.
        n = len(poly)-1
        h = [sum(comb(n-i, j-i)*poly[i] for i in range(j+1)) for j in range(n+1)]
        assert all(h)
        signs = ''.join('+' if v > 0 else '-' for v in h)
        assert signs[0] == '+' and signs.count('+-') == int(bool(k)) and '-+' not in signs
        endpoints = []
        if k:
            for a, sign in ((k, 1), (k+1, -1)):
                value = sum(v*Q(a, 10**8)**i for i, v in enumerate(poly))
                assert sign*value > 0
                endpoints.append(value)
        # Persistence is x=1-r. Divide by the binomial factors and reverse to
        # make the exact coefficients directly comparable to the Lean input.
        bernstein = [v/comb(n, i) for i, v in enumerate(h)][::-1]
        assert all(a < b for a, b in zip(bernstein, bernstein[1:]))
        results[label] = dict(descartes=signs, values_at_bracket=endpoints,
                              bernstein_in_persistence=bernstein)
    return dict(tree=tree, local=queue, comparisons=results)


def integer_matches():
    # Compute extremal live and first-crossing ETXs at each CUSUM level.
    # Monotonicity in e makes the endpoints sufficient even for noninterval sets.
    result = {}
    for g in range(1, 11):
        def step(e, bit):
            return e+g*((10 if bit else 50)-e)//10

        bound = 10
        h = 0
        while step(bound, 0) != bound:
            bound = step(bound, 0)
            h += 1
            lo, hi = [10]+[51]*h, [10]+[0]*h
            changed = True
            while changed:
                changed = False
                for s in range(h):
                    if lo[s] == 51:
                        continue
                    for bit in (0, 1):
                        u = max(0, s+1-2*bit)
                        a, b = step(lo[s], bit), step(hi[s], bit)
                        if a < lo[u] or b > hi[u]:
                            changed = True
                            lo[u], hi[u] = min(a, lo[u]), max(b, hi[u])
            start, end = max(0, max(hi[:-1])-20), lo[-1]-21
            if start <= end:
                result.setdefault(h, {})[g] = [start, end]
    assert result == {1: {g: [0, 4*g-11] for g in range(3, 11)},
                      2: {4: [13, 14], 5: [16, 19], 6: [18, 22],
                          7: [20, 25], 8: [23, 27], 9: [26, 28]},
                      3: {4: [19, 20]}}
    return result


def dual(d, H=10):
    # Score a stop at each prefix by summing over actual latent change times.
    # A word is indexed by its digits following a leading one. Hazard is 1/d.
    scale = (4*d)**H
    stop = {}
    for i in range(1, 2**(H+1)):
        seq = bin(i)[3:]
        t, f, a = len(seq), 0, 0
        for k in range(t+1):  # k good attempts before the change, k=t means censored.
            weight = (d-1)**k * (1 if k == t else d**(t-k-1))
            weight *= 3**(seq[:k].count('1')+seq[k:].count('0'))*(4*d)**(H-t)
            f += weight*seq[k:].count('0')
            if k == t and t < H:
                a = weight
        stop[i] = a, f

    def best(penalty):
        # Minimum F + penalty*A. Return both extremal A values among minimizers.
        values = {}
        for i in range(2**(H+1)-1, 0, -1):
            a, f = stop[i]
            options = [(penalty.numerator*a+penalty.denominator*f, a, a)] if i > 1 else []
            if i < 2**H:
                options.append(tuple(x+y for x, y in zip(values[2*i], values[2*i+1])))
            v = min(z[0] for z in options)
            values[i] = (v, min(z[1] for z in options if z[0] == v),
                         max(z[2] for z in options if z[0] == v))
        v, a0, a1 = values[1]
        return [(a, Q(v-penalty.numerator*a, penalty.denominator)) for a in (a0, a1)]

    # Start with forced censoring and the immediate alarm after one observation.
    left = (0, sum(stop[i][1] for i in range(2**H, 2**(H+1))))
    right = tuple(a+b for a, b in zip(stop[2], stop[3]))
    target = Q(scale, 10)
    while left[0] < target < right[0]:
        slope = Q(left[1]-right[1], right[0]-left[0])
        low, high = best(slope)
        if low[0] <= target <= high[0]:
            value = (low[1]+slope*(low[0]-target))/scale
            assert value == (high[1]+slope*(high[0]-target))/scale
            assert round(value*10**6) == {32: 665213, 8: 1686127, 4: 1783141}[d]
            return dict(penalty=slope, false_range=[Q(low[0], scale), Q(high[0], scale)],
                        failures=value)
        if high[0] < target:
            assert high[0] > left[0]
            left = high
        else:
            assert low[0] < right[0]
            right = low
    raise AssertionError("support not found")


def line(reset, jitter, horizon=768):
    # Forward mass by (number of edges left, length, phase, scheduled offset, sign).
    # Each frame has common denominator 4*4*8 for reception, sign and fresh offset.
    def offsets(i):
        return range(i//2, i) if jitter else [i-1]

    start = 4 if reset else 16
    choices = offsets(start)
    states = {(3, start, 0, u, s): 1 for u in choices for s in (0, 1)}
    scale, mean, generating = len(states), 0, 0
    for t in range(1, horizon+1):
        out = {}
        done = 0
        for (k, i, a, u, s), mass in states.items():
            success = (1+2*s) if a == u else 0
            if success:
                if k == 1:
                    done += mass*success*32
                else:
                    # Another independent, stationary link. Fixed intervals are synchronized.
                    j, b = (4, 0) if reset else (16, t % 16)
                    options = offsets(j)
                    for v in options:
                        for sign in (0, 1):
                            key = k-1, j, b, v, sign
                            out[key] = out.get(key, 0)+mass*success*(16//len(options))
            j, b = (min(16, 2*i), 0) if a+1 == i else (i, a+1)
            options = offsets(j) if b == 0 else [u]
            for v in options:
                for sign in (0, 1):
                    key = k, j, b, v, sign
                    factor = (4-success)*(3 if sign == s else 1)*(8//len(options))
                    out[key] = out.get(key, 0)+mass*factor
        mean = mean*128 + t*done
        generating = generating*1024 + done*7**t
        scale *= 128
        assert sum(out.values())+done == sum(states.values())*128
        states = out
    tail = Q(sum(states.values()), scale)
    # Even after an elapsed offset the next attempt is <=32 frames away.
    # Every attempt succeeds with conditional probability >=1/4.
    m = Q(mean, scale)+tail*horizon
    g = Q(generating, scale*8**horizon)
    assert 0 <= tail < Q(1, 10**8)
    a, b = round(m*10**4), round(g*10**6)
    assert a == round((m+tail*3*32*4)*10**4) and b == round((g+tail)*10**6)
    assert (a, b) == {(False, False): (960002, 247), (True, False): (480235, 41623),
                      (False, True): (794759, 4474), (True, True): (435645, 55455)}[reset, jitter]
    return dict(reset=reset, jitter=jitter, mean_1e4=a, before_redraw_1e6=b,
                horizon=horizon, tail_ceiling_1e10=int(-(-10**10*tail//1)))


def feedback(d, z, horizon=4):
    # Four hidden signs. Use unnormalized joint masses, maximizing over complete
    # finite ACK trees. Separately disclose the hidden state two turns ago.
    masks = range(4)
    def move(mass):
        return [sum(mass[i]*(1-z)**(i^j).bit_count()*(1+z)**(2-(i^j).bit_count())/4
                    for i in masks) for j in masks]

    def event(mass, edge, ok):
        return [v*(1+d if (m >> edge) & 1 == ok else 1-d)/2 for m, v in enumerate(mass)]

    def optimal(mass, n):
        def choose(i):
            value = sum(event(mass, i, 1))
            if n > 1:
                value += sum(optimal(move(event(mass, i, bit)), n-1) for bit in (0, 1))
            return value
        return max(choose(0), choose(1))

    enhanced = 0
    for s in masks:
        old = move([Q(s == m, 4) for m in masks])
        values = [sum(optimal(move(event(old, i, x)), 1) for x in (0, 1)) for i in (0, 1)]
        assert values[0] == values[1]
        enhanced += values[0]
    assert enhanced == Q(1, 2)+d*z*max(d, z+d*(1-z*z)/2)/4
    value = optimal([Q(1, 4)]*4, horizon)
    gap = Q(1, 2)+(horizon-1)*enhanced-value
    assert gap >= 0 and (gap == 0) == (d*(1+z*z) >= 2*z)
    return dict(d=d, z=z, enhanced=enhanced, ack_only_total=value,
                horizon=horizon, gap_after_initial_turn=gap)


def silence():
    # With replenishment before every attempt, one preceding ACK delays shutdown.
    lengths = []
    for warm in (False, True):
        x = Radio(False)
        for t in range(22):
            while len(x.q[1]) < x.K:
                x.admit(1, t)
            if not x.exit_ready(0):
                break
            x.send(t, 2, int(warm and t == 0))
        assert not x.exit_ready(0)
        lengths.append([t-int(warm), x.e[2]])
    assert [z[0] for z in lengths] == [16, 20]
    # At K=H+V the fixed rule can stop even on a perfect radio.
    counts = {}
    for k in (2, 3):
        x = Radio(False, narrow=True)
        x.K = k
        for t in range(64):
            x.admit(0, t)
            i = x.route()
            if i is not None:
                x.send(t, i, 1)
            for j in (0, 1):
                if t % x.period == x.period-1:
                    x.hear(j, 1)
                elif x.exit_ready(j):
                    x.send(t, j+2, 1)
        counts[k] = dict(last=x.last, deliveries=len(x.delays), end=list(map(len, x.q)))
        if k == 2:
            assert x.report == [1, 1] and x.route() is None
            assert not any(x.exit_ready(j) for j in (0, 1))
    assert counts[2] == dict(last=4, deliveries=1, end=[2, 1, 1])
    assert counts[3] == dict(last=63, deliveries=59, end=[2, 1, 2])
    return dict(retained_failures_and_cost=lengths, fixed=counts)


if __name__ == '__main__':
    print(json.dumps(dict(
        status="pass",
        short=short_tapes(), anchors={str(r): anchors(r) for r in (Q(1, 8), 1)},
        held_out={str(r): anchors(r, first=101) for r in (Q(1, 8), 1)},
        anchor_order=["delivered", "transmissions", "delay_sum", "tail", "cap", "resident", "p95"],
        crossover=crossover(), matches=integer_matches(),
        deadlines={str(Q(1, d)): dual(d) for d in (32, 8, 4)},
        propagation=[line(r, j) for r, j in product((False, True), repeat=2)],
        feedback=[feedback(d, z) for d, z in ((Q(4, 5), Q(1, 4)), (Q(3, 5), Q(1, 3)),
                                             (Q(1, 3), Q(3, 4)))],
        silence=silence()), default=str, sort_keys=True, allow_nan=False))

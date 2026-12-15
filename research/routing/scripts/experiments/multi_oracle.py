"""Independent exact checks of labelled schedules, redraws and silent branches."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, permutations
from math import gcd, lcm
import json


@cache
def subsets(mask):
    return tuple(x for x in range(mask + 1) if not x & ~mask)


def matchings(graph):
    """Use the next source at one new relay or leave it idle."""
    menu = {0}
    for row in graph:
        menu |= {a | i for a in menu for i in subsets(row & ~a) if i.bit_count() == 1}
    return tuple(sorted(menu))


def graphs(d):
    masks = range(2**d)
    relabels = [[sum(1 << p[i] for i in range(d) if m >> i & 1) for m in masks]
                for p in permutations(range(d))]
    passed = set()
    for n in range(1, d + 1):
        for rows in combinations_with_replacement(tuple(masks)[1:], n):
            menu = matchings(rows)
            if any(1 << i not in menu for i in range(d)) or menu in passed:
                continue
            passed.update(tuple(sorted(perm[a] for a in menu)) for perm in relabels)
            yield rows


def solve(rows):
    """Integral elimination and rational back substitution."""
    n = len(rows)
    for i in range(n):
        j = next(k for k in range(i, n) if rows[k][i])
        rows[i], rows[j] = rows[j], rows[i]
        for k in range(i + 1, n):
            if rows[k][i]:
                u, w = rows[i][i], rows[k][i]
                tmp = [a*u - b*w for a, b in zip(rows[k], rows[i])]
                c = gcd(*tmp) or 1
                rows[k] = [a//c for a in tmp]
    x = [Q(0)] * n
    for i in reversed(range(n)):
        rest = sum((a*b for a, b in zip(rows[i][i+1:n], x[i+1:])), Q(0))
        x[i] = (rows[i][-1] - rest) / rows[i][i]
    return x


class Lab:
    def __init__(self, graph, num=1, den=2):
        d = max(graph).bit_length()
        self.full = full = (1 << d) - 1
        self.states = states = sorted(((f, l) for f in subsets(full) for l in subsets(full ^ f)),
                                      key=lambda z: -(z[0] | z[1]).bit_count())
        self.menu = matchings(graph)
        self.choices = {l: tuple(x for x in self.menu if not x & ~l) for l in subsets(full)}
        self.best = {l: max(opts, key=int.bit_count) for l, opts in self.choices.items()}
        self.probes = {(f, l): tuple((i, (f | i, l), (f, l | i)) for i in subsets(full ^ f ^ l)
                                     if i.bit_count() == 1) for f, l in states}
        self.d, self.num, self.den, self.mass = d, num, den, den**d
        self.law = {(f, l): (den-num)**f.bit_count()*num**l.bit_count()*den**(full ^ f ^ l).bit_count()
                    for f, l in states}
        self.reveal = {(f, l, a): tuple(((f | i, l | (a ^ i)), self.law[f | i, l | (a ^ i)])
                                        for i in subsets(a))
                       for f, l in states for a in subsets(full ^ f ^ l)}

    def optimise(self, v, unit, epoch, p, *, announced=False, timed=False):
        """One unit of time per redraw. A probe alone spends zero time.

        Scores are in units 1/(b * price denominator), with extra integral
        scales for the redraw and for up to d successive optional probes.
        """
        den, num, z = self.den, self.num, self.mass
        shift = {(f, l, a): sum((v[w] - v[f, l])*prob for w, prob in events)
                 for (f, l, a), events in self.reveal.items()}
        scale = p.numerator*unit*z
        nxt, policy = {}, {}
        for f, l in self.states:
            choices = self.choices[l]

            @cache
            def hold(c, left):
                # After the opener, a slot with no new test can move to
                # the end. The final test tries every uncompressed slot.
                a = self.best[c]
                top = (scale*left*a.bit_count(), (a,)*left)
                if left:
                    for a in choices:
                        if not timed and not a & ~c:
                            continue
                        h, tr = hold(c | a, left-1)
                        if not announced:
                            h += shift[f, c, a & ~c]
                        top = max(top, (scale*a.bit_count() + h, (a,) + tr))
                return top

            # All residents and all opening admissions form ONE observation.
            h, tr = max((scale*a.bit_count() + shift[0, 0, f | a] + hold(a, epoch-1)[0],
                         (a,) + hold(a, epoch-1)[1]) for a in choices)
            val = z*(v[0, 0]*z + h - epoch*p.denominator*unit*z*f.bit_count())
            action = tr
            for i, dead, live in self.probes[f, l]:
                w, r = divmod((den-num)*nxt[dead] + num*nxt[live], den)
                assert not r
                if w > val:
                    val, action = w, i
            nxt[f, l], policy[f, l] = val, action
        return nxt, policy

    def inspect(self, v, policy, counts):
        for x in self.states:
            f, l = x
            for i, dead, live in self.probes[x]:
                counts['comparisons'] += 1
                assert v[dead] <= v[x] <= v[live], (self.menu, self.num, self.den, x, i)
            tr = policy[x]
            if isinstance(tr, tuple):
                c = 0
                for a in tr:
                    c |= a
                if c != l:
                    counts['pruned'] += 1
                    assert v[f, c] == v[x], (self.menu, self.num, self.den, x, c)

    def finite(self, epoch, p, steps, counts, announced=False):
        v, unit = dict.fromkeys(self.states, 0), 1
        for _ in range(steps):
            v, policy = self.optimise(v, unit, epoch, p, announced=announced)
            unit *= self.mass**2
            self.inspect(v, policy, counts)
        return v, policy

    def row(self, x, tr, announced):
        """Build a candidate law directly by enumerating all full masks."""
        f, l = x
        if isinstance(tr, int):
            return {(f | tr, l): self.mass*(self.den-self.num)//self.den,
                    (f, l | tr): self.mass*self.num//self.den}
        probs = Counter()
        for down in subsets(self.full):
            seen = 0
            for a in tr:
                seen |= f | a
                if announced or (seen & down) != f:
                    break
            probs[down & seen, seen & ~down] += self.law[down, self.full ^ down]
        assert sum(probs.values()) == self.mass
        return probs

    def replay(self, x, act, v, announced, counts):
        """Run a slot-level queue experiment on a fresh mask and then a copy."""
        f, l = x
        score = 0
        for down in subsets(self.full):
            occupied, seen = f, 0
            tr = act[x]
            for a in tr:
                assert not a & occupied and a in self.choices[l]
                occupied |= a
                seen |= occupied
                occupied &= down
                if announced or occupied != f:
                    # A visible change permits probing still untested labels.
                    tr = act[occupied, seen ^ occupied]
                    while isinstance(tr, int):
                        assert tr in self.menu and not tr & seen
                        seen |= tr
                        occupied = (occupied | tr) & down
                        tr = act[occupied, seen ^ occupied]
                    break
            else:
                # Silent redraw. Keep the original schedule even if the set
                # of marks just shrank. Never consult the new marks here.
                counts['silent'] += 1
                assert v[occupied, seen ^ occupied] == v[x]
            settled = occupied, seen ^ occupied
            score += v[settled] * self.law[down, self.full ^ down]
            for a in tr:
                assert a in self.choices[settled[1]] and not a & occupied
                occupied = (occupied | a) & down
                assert occupied == settled[0]
            counts['mask_replays'] += 1
        return score

    def steady(self, epoch, p, counts, announced=False, steps=8):
        raw, policy = self.finite(epoch, p, steps, Counter(), announced)
        # Equal finite values suggest a quotient. Only the final full,
        # labelled Bellman test certifies that candidate.
        keys = list(dict.fromkeys(raw.values()))
        pos = {x: keys.index(v) for x, v in raw.items()}
        rows = []
        for h in range(len(keys)):
            x = next(s for s in self.states if pos[s] == h)
            tr = policy[x]
            row = [0] * (len(keys) + 2)
            row[h] += self.mass
            for y, a in self.row(x, tr, announced).items():
                row[pos[y]] -= a
            if isinstance(tr, tuple):
                row[-2] = self.mass
                row[-1] = self.mass*(p.numerator*sum(a.bit_count() for a in tr)
                                     - p.denominator*epoch*x[0].bit_count())
            rows.append(row)
        row = [0] * (len(keys) + 2)
        row[pos[0, 0]] = 1
        rows.append(row)
        *terms, g = solve(rows)
        unit = lcm(g.denominator, *(a.denominator for a in terms))
        v = {x: int(unit*terms[pos[x]]) for x in self.states}
        nxt, act = self.optimise(v, unit, epoch, p, announced=announced, timed=True)
        self.inspect(v, act, counts)
        for x in self.states:
            if nxt[x] != self.mass**2*(v[x] + g*unit):
                raise ValueError((self.menu, x, p, epoch, nxt[x], v[x], g))
            tr = act[x]
            if isinstance(tr, tuple):
                reward = p.numerator*sum(a.bit_count() for a in tr) - p.denominator*epoch*x[0].bit_count()
                total = self.replay(x, act, v, announced, counts)
                assert self.mass*(v[x] + (g-reward)*unit) == total
            else:
                assert self.mass*v[x] == sum(v[y]*a for y, a in self.row(x, tr, announced).items())
            counts['verified_states'] += 1
        counts['supports'] += 1
        return g/(p.denominator*epoch), {x: Q(y, unit*p.denominator*epoch) for x, y in v.items()}


# (price, expected support). These numbers are targets, never policy inputs.
FOUR = {
    3: [('9/7', '2/7'), ('149/91', '10/13')],
    9: [('9/7', '2/7'), ('15381/11851', '512/1693'), ('1269/875', '67/125'), ('261/91', '36/13')],
    10: [('114/91', '23/91'), ('90/71', '77/284'), ('23090/17931', '21337/71724'),
         ('10/7', '57/112'), ('290/91', '2393/728')],
    17: [('969/847', '122/847'), ('153/127', '28/127'), ('39253/32099', '7856/32099'),
         ('85/63', '295/672'), ('17/7', '239/112'), ('493/91', '629/91')],
    18: [('342/301', '41/301'), ('6/5', '13/60'), ('41562/34123', '32865/136492'),
         ('90/67', '465/1072'), ('18/7', '265/112'), ('522/91', '5409/728')]
}


def main():
    finite, steady = Counter(), Counter()
    menus = list(graphs(4))
    assert len(menus) == 9
    price = Q(63, 50)
    by_graph = {}
    for graph in menus:
        for s, t in [(1, 2), (1, 4), (2, 3), (9, 10)]:
            lab = Lab(graph, s, t)
            for b in (2, 3, 10, 18):
                for p in [Q(t-s, s), price*(t-s)/s, Q(4)*(t-s)/s]:
                    lab.finite(b, p, 4, finite)
                    finite['settings'] += 1
        by_graph[str(graph)] = [str(Lab(graph).steady(10, p, steady)[0])
                                for p in (price, Q(3, 2), Q(4))]
    assert by_graph['(3, 13)'] == ['67/256', '7490071/12796000', '12393/2800']
    assert by_graph['(7, 11)'] == ['67/256', '4457/7168', '3355/728']
    for b, pairs in FOUR.items():
        for p, target in pairs:
            g, _ = Lab((15, 15)).steady(b, Q(p), steady)
            assert g == Q(target)

    anchors = {
        (7, 7): ('67/256', '131/500'),
        (7, 7, 56, 56): ('222785631931/425264384000', '131/250'),
        (7, 14, 28): ('1289519/2880000', '43/96')
    }
    for graph, pair in anchors.items():
        for flag, target in enumerate(pair):
            g, _ = Lab(graph).steady(10, price, steady, bool(flag))
            assert g == Q(target)

    # E is a reachable singleton, yet making its probe compulsory loses bias.
    lab = Lab((3, 12, 21))
    assert 16 in lab.menu
    g, v = lab.steady(10, price, steady)
    assert g == Q(1069, 2400)
    penalties = {i: v[0, 0] - (v[x] + v[y])/2 for i, x, y in lab.probes[0, 0]}
    assert penalties == {1: 0, 2: 0, 4: 0, 8: 0, 16: Q(178219467067, 1549223643750)}
    results = []
    for n in (1, 2):
        raw, _ = lab.finite(10, price, n, Counter())
        denom = 10*price.denominator*lab.mass**(2*n)
        results.append((Q(raw[0, 0], denom), Q(raw[16, 0] + raw[0, 16], 2*denom)))
    assert results == [(Q(923, 1600), Q(923, 1600)), (Q(3283, 3200), Q(15697, 16000))]
    loss = results[-1][0] - results[-1][1]
    assert loss == Q(359, 8000)
    print(json.dumps({
        'finite': finite, 'steady': steady, 'four_label_menus': by_graph,
        'complete_four_supports': sum(map(len, FOUR.values())),
        'hidden_and_flagged': {str(graph): pair for graph, pair in anchors.items()},
        'AB_CD_ACE': {'support': str(g), 'E_slack': str(penalties[16]), 'two_round_loss': str(loss)}
    }, sort_keys=True))


if __name__ == '__main__':
    main()

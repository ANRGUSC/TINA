"""Finite old-mask query game and packet checks for the two block simulations."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json


def choices(rows):
    menu = {0}
    for row in rows:
        menu |= {a | (1 << i) for i in range(row.bit_length()) if row >> i & 1
                 for a in menu if not a >> i & 1}
    return tuple(sorted(menu))


def game(rows, law, price, b, p, rounds):
    """Exact optimum of the finite approximation at the specified grid.
    law is indexed by the mask of failed exits. No redraw bit is exposed.
    """
    assert sum(law) == 1 and 0 < p < 1 and rounds > 0
    menu = choices(rows)
    bits = tuple(x for x in menu if x.bit_count() == 1)

    def split(prior, tested):
        partitions = {}
        for down, mass in enumerate(prior):
            if mass:
                vec = partitions.setdefault(down & tested, [Q(0)]*len(law))
                vec[down] = mass
        for observed, vec in partitions.items():
            w = sum(vec)
            yield w, observed, tuple(x/w for x in vec)

    @cache
    def pre(n, old, occ, queried):
        if not n:
            return Q(0)
        current = tuple((1-p)*x+p*y for x, y in zip(old, law))
        best = slot(n, current, occ, b)
        for bit in bits:
            if not bit & (queried | occ):
                value = sum(w*pre(n, post, occ | hit, queried | bit)
                            for w, hit, post in split(old, bit))
                best = max(value, best)
        return best

    @cache
    def slot(n, current, occ, left):
        if not left:
            return pre(n-1, current, occ, 0)
        return max(price*a.bit_count()+sum(
            w*(slot(n, post, hit, left-1)-hit.bit_count())
            for w, hit, post in split(current, a | occ))
                   for a in menu if not a & occ)

    score = sum(w*pre(rounds, tuple(Q(i == j) for i in range(len(law))), 0, 0)
                for j, w in enumerate(law) if w)
    return score/(b*rounds)


def one_trial(entry, real, failed, actions, old, released):
    """Replay one virtual epoch while suppressing offers to occupied relays."""
    virtual = entry
    reward = [0, 0]
    ideal = [0, 0]
    for a in actions:
        if a & virtual:
            return None
        sends = a & ~real
        tested = real | sends
        wanted = virtual | a
        missing = wanted & ~tested
        # A missing virtual entrant can only have departed after the change.
        assert not missing & ~entry and not missing & failed
        if missing:
            assert released and (missing & old) == missing
        real = tested & failed
        observed = real & wanted
        assert observed == wanted & failed
        virtual = observed
        reward[0] += sends.bit_count()
        reward[1] += real.bit_count()
        ideal[0] += a.bit_count()
        ideal[1] += virtual.bit_count()
    assert not virtual & ~real
    return real, virtual, reward, ideal


def replay(rows, b):
    """Exhaust every pre- and post-change action string compatible with feedback."""
    actions = list(product(choices(rows), repeat=b))
    full = (1 << max(rows).bit_length())-1
    checked = stable = 0
    for old in range(full+1):
        for entry in range(full+1):
            if entry & ~old:
                continue
            for initial in range(full+1):
                if entry & ~initial or initial & ~old:
                    continue
                for before in actions:
                    first = one_trial(entry, initial, old, before, old, False)
                    if not first:
                        continue
                    real, end, _, _ = first
                    again = one_trial(entry, real, old, before, old, False)
                    assert again[:2] == first[:2]
                    if end == entry:
                        stable += 1
                        a, f = first[2]
                        assert first[3] == [a, f-b*(initial ^ entry).bit_count()]
                    for new in range(full+1):
                        for after in actions:
                            # The two action strings must coincide through the
                            # first mismatch. Any legal suffix is allowed.
                            occ = entry
                            for x, y in zip(before, after):
                                if x != y:
                                    break
                                if (occ | x) & (old ^ new):
                                    break
                                occ |= x & old
                            if x != y:
                                continue
                            change = one_trial(entry, real, new, after, old, False)
                            if not change:
                                continue
                            last = one_trial(entry, change[0], new, after, old, True)
                            assert change[:2] == last[:2]
                            if end == entry:
                                assert not (last[0] & ~last[1]) & ~(initial & ~entry & new)
                            checked += 1
    return checked, stable


def check():
    clock = 0
    for k in (2, 3, 5, 10):
        p = Q(1, k*k)
        for n in range(1, 65):
            r = 2*p/(2*n+1)
            assert p//r == n
            none = (1-r)**n
            single = n*r*(1-r)**(n-1)
            assert none >= 1-p and 0 <= p-single <= r+p*p
            clock += 1
    tests = [replay(rows, b) for rows, b in [((3,), 3), ((3, 6), 2), ((7,), 2)]]
    examples = {}
    for rows in [(3,), (1, 2)]:
        for a in (0, 1, 2):
            law = tuple(Q(v, 4) for v in (a, 2-a, 2-a, a))
            val = game(rows, law, Q(3, 2), 2, Q(1, 4), 2)
            assert 0 <= val <= Q(3, 2)*len(rows)
            examples[str((rows, a))] = val
    # One draw known before a single trial. On a reported working
    # label send twice. On a dead one the opening gamble has negative
    # expected score, but the final offer alone has positive score.
    one = game((1,), (Q(1, 2),)*2, Q(3, 2), 2, Q(1, 4), 1)
    assert one == ((7*3-Q(1, 2))/8+(Q(1, 2)+Q(1, 8)))/4 == Q(51, 64), one
    return dict(status='pass', clock=clock, packet_traces=sum(a for a, _ in tests),
                stable=sum(a for _, a in tests), two_rounds=examples, one=one)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(json.dumps(check(), default=str, sort_keys=True, indent=2))

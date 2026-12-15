"""Exact checks for the common-age held policy on K_2,3. Standard library only."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

ZERO, ONE = F(0), F(1)
RATES = (F(1, 2), F(1, 5), F(1, 17), F(1, 103))


def costs(r, d):
    """Index charges and values by report bit, then by capped idle gap."""
    p, h, q = 1-r, r/2, 1-r/2
    dead = [1+p**d-q**g*(1+p**(d-g)) for g in range(d+1)]
    live = [1-p**d-q**g*(1-p**(d-g)) for g in range(d+1)]
    wait = [sum(h*q**(j-1)*live[g+j] for j in range(1, d-g+1))
            + q**(d-g)*live[d] for g in range(d+1)]
    return (dead, live), (wait, live)


def hidden_histories(r, d):
    """Propagate the actual old bit and queue over every intervening action word."""
    p, h = 1-r, r/2
    price, _ = costs(r, d)
    checked = 0
    for bit, full in ((0, 0), (0, 1), (1, 0)):
        for actions in product((0, 1), repeat=d):
            states = {(bit, full): ONE}
            gap = d
            for send in actions:
                nxt = defaultdict(F)
                for (old, occupied), mass in states.items():
                    for new, weight in ((old, p), (0, h), (1, h)):
                        after = (not new) and (occupied or send)
                        nxt[new, after] += mass * weight
                states = nxt
                gap = 0 if send else min(gap+1, d)
            assert sum(states.values()) == 1
            # On the subsequent epoch only a copy counts in B.
            twice_b = 2*p*states.get((0, 0), ZERO)
            assert twice_b >= p*price[bit][gap]
            if bit or full or gap < d:
                assert twice_b == p*price[bit][gap]
            checked += 1
    return checked


def all_actions(r, d):
    """Check both commands, both reports and every gap, including the cap."""
    p, h, q = 1-r, r/2, 1-r/2
    price, value = costs(r, d)
    dead, live = price
    wait, _ = value
    v = wait[0]
    assert v == h*sum(q**(2*g)*(1+p**(d-1-g)) for g in range(d))
    checked = 0
    for g in range(d+1):
        j, k = min(g+1, d), min(g+2, d)
        assert q*(dead[j]-dead[g]) == q*(dead[k]-dead[j])+h*(live[k]-live[j])
        assert 0 <= wait[j]-wait[g] <= dead[j]-dead[g]
        for bit, send in product((0, 1), repeat=2):
            idx = 0 if send else j
            future = q*value[bit][idx] + h*value[1-bit][idx]
            paid = send*price[bit][g] + future - value[bit][g]
            bound = (2*bit-1)*send*h*v
            assert paid >= bound
            if (not send or bit) and (not bit or send or g == d):
                assert paid == bound
            checked += 1
    return checked


def reserve(gaps, mask, d):
    protected = {i for i, g in enumerate(gaps) if g < d}
    live = {i for i in range(3) if mask & (1 << i)}
    assert len(protected) <= 2
    active = (live & protected) | set(sorted(live - protected)[:2-len(protected)])
    held = protected - live
    assert len(active) == min(len(live), 2-len(held))
    return active, held


def reservation_process(r, d, epochs):
    """Exact finite distributions from empty reservations and uniform reports."""
    p, h, q = 1-r, r/2, 1-r/2
    price, value = costs(r, d)
    states = {((d, d, d), z): F(1, 8) for z in range(8)}
    sent = []
    previous_value = None
    count = 0
    for _ in range(epochs):
        nxt = defaultdict(F)
        uses = held = held_live = charge = now = ZERO
        for (gaps, mask), mass in states.items():
            active, reserved = reserve(gaps, mask, d)
            uses += len(active)*mass
            held += len(reserved)*mass
            held_live += len(reserved)*mask.bit_count()*mass
            now += mass*sum(value[(mask >> i) & 1][g] for i, g in enumerate(gaps))
            charge += mass*sum(price[1][gaps[i]] for i in active)
            after = tuple(0 if i in active else min(d, g+1) for i, g in enumerate(gaps))
            for z in range(8):
                nxt[after, z] += mass*((z == mask)*p + r/8)
            count += 1
        assert sum(nxt.values()) == 1
        assert held_live == held
        assert held == sum(h*q**j*sent[-1-j] for j in range(min(d, len(sent))))
        assert uses + held/2 >= F(11, 8)
        if previous_value is not None:
            assert now == previous_value
        previous_value = now + h*value[0][0]*uses - charge
        sent.append(uses)
        states = nxt
    final = sum(mass*sum(value[(mask >> i) & 1][g] for i, g in enumerate(gaps))
                for (gaps, mask), mass in states.items())
    assert final == previous_value
    assert sum(sent)*(1+d*h/2) >= F(11, 8)*epochs
    return count


def exp_bounds(x, terms=14):
    """Taylor sum through terms and a geometric majorant of the omitted tail."""
    assert 0 < x < 1
    low = term = ONE
    for i in range(1, terms+1):
        term *= x/i
        low += term
    return low, low + term*x/(terms+1)/(1-x/(terms+2))


def crossing():
    lo, hi = (F(n, 10**18) for n in (57568936240168542, 57568936240168543))
    assert 101*exp_bounds(lo)[1] + 35*lo < 109
    assert 101*exp_bounds(hi)[0] + 35*hi > 109
    assert 0 < lo < hi < F(1, 8)
    # The reservation bound is strict at 1/8 because exp(-x) > 1-x.
    x = F(1, 8)
    assert 11*(2-x) == 20*(1+x/4)
    assert exp_bounds(hi)[1] < F(37, 33) < exp_bounds(x)[0]
    assert exp_bounds(x)[1] < F(3, 2)
    return "0.057568936240168542 < alpha* < 0.057568936240168543"


if __name__ == "__main__":
    import json
    if not __debug__:
        raise RuntimeError("Enable assertions")
    histories = sum(hidden_histories(r, d) for r in RATES for d in range(8))
    actions = sum(all_actions(r, d) for r in RATES for d in range(17))
    visits = sum(reservation_process(r, d, 12) for r in RATES[:3] for d in range(5))
    print(json.dumps(dict(status="pass", histories=histories, actions=actions,
                          reservation_visits=visits, interval=crossing()), sort_keys=True))

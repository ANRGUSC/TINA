"""Rational packet and graph checks for the common-age price plateau."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json


def table(s, r, d):
    q, p, u = 1-s, 1-r, 1-r*s
    z = p**(d+1)
    beta, gamma = s+q*z, s-s*z
    D = [[q+(s-x)*p**d-u**i*(q+(s-x)*p**(d-i)) for i in range(d+1)]
         for x in (0, 1)]
    wait = [D[1][d]]
    for i in range(d, 0, -1):
        wait.append(u*wait[-1]+r*s*D[1][i])
    F = [wait[::-1], D[1]]
    V = F[0][0]
    # Finite geometric sum, including the removable singularity.
    w = u*u
    mixed = ((w**d-p**d)/(w-p) if w != p else d*p**(d-1))
    assert V == q*r*(s*(1-w**d)/(1-w)+q*mixed)
    for i in range(d+1):
        j, k = min(i+1, d), min(i+2, d)
        assert 0 <= F[1][i] <= F[0][i] <= 1
        assert F[0][i]-V <= u*D[0][i]
        assert u*(D[0][j]-D[0][i]) == u*(D[0][k]-D[0][j])+r*s*(D[1][k]-D[1][j])
        if i < d:
            assert D[0][j]-D[0][i] == r*q*s*u**i*(1-p**(d-i-1))
            assert D[1][j]-D[1][i] == r*q*u**i*(s+q*p**(d-i-1))
    c = min(p*V, z)
    A, B = 1-beta+q*c/s, 1-gamma-c
    eta = A/beta
    assert beta*B-gamma*A == z-c >= 0
    assert eta == q/s*(1-(z-c)/beta)
    return D, F, V, z, (gamma, beta), c, eta


def histories(s, r, d, stats):
    """At a reported bit expand every word of commands before the new one.
    Counts use actual service and occupancy, with successful exits prepaid.
    """
    q, p, u = 1-s, 1-r, 1-r*s
    D, F, V, z, prob, c, eta = table(s, r, d)
    factor = c/(r*s*V) if V else 0
    transition = (((0, u), (1, r*s)), ((0, r*q), (1, 1-r*q)))
    for (x, full), word in product(((0, 0), (0, 1), (1, 0)), product((0, 1), repeat=d)):
        state = {(x, full): Q(1)}
        gap = d
        for send in word:
            nxt = Counter()
            for (old, occ), mass in state.items():
                for live, weight in transition[old]:
                    nxt[live, int((send or occ) and not live)] += mass*weight
            state = nxt
            gap = 0 if send else min(gap+1, d)
        assert sum(state.values()) == 1
        blocked = p*state.get((0, 0), Q(0))
        assert blocked >= p*D[x][gap]
        if x or full or gap < d:
            assert blocked == p*D[x][gap]
        stats['words'] += 1
        for send in (0, 1):
            future = 0 if send else min(d, gap+1)
            drift = sum(w*F[live][future] for live, w in transition[x])-F[x][gap]
            charge = send*D[x][gap]+drift
            assert charge >= send*r*V*(x-s)
            residual = send*(1-(1+eta)*prob[x]+blocked/(r*s))+factor*drift
            assert residual >= 0
            if p*V <= z and (not x and not send or x and (send or gap == d)):
                assert residual == 0
                stats['reservation_equalities'] += 1
            if p*V >= z and gap == 0 and send and d:
                assert residual == 0
                stats['fixed_equalities'] += 1
            # One held epoch of b slots. T counts actual attempts, excluding drain.
            for b in (2, 3, 7):
                score = change = Q(0)
                for (old, start), mass in state.items():
                    for live, weight in transition[old]:
                        occ, admissions, attempts = start, 0, 0
                        for _ in range(b):
                            admissions += int(send and not occ)
                            occ = int(occ or send)
                            attempts += send+occ
                            occ *= 1-live
                        t = attempts+occ-start
                        score += mass*weight*(t-(2+q/s+eta)*admissions)/b
                        change += mass*weight*(occ-start)
                kappa = ((b-1)*q/s-(1+eta))/b
                assert score+(1/(r*s)-1)*change+factor*drift == residual+kappa*send*change
                stats['packet_checks'] += 1


def graph(rows):
    choices = [[0]+[1 << j for j in range(3) if row >> j & 1] for row in rows]
    sets = {sum(a) for a in product(*choices) if len(set(a)-{0}) == sum(map(bool, a))}
    rank = [max(a.bit_count() for a in sets if not a & ~mask) for mask in range(8)]
    policy = {}
    for protected, live in product(sets, range(8)):
        cover = min(a for a in sets if not protected & ~a and not a & ~(protected | live)
                    and a.bit_count() == rank[protected | live])
        use, reserve = cover & live, protected & ~live
        assert use.bit_count()+reserve.bit_count() >= rank[live]
        assert (use | reserve) in sets
        policy[protected, live] = use, reserve
    return policy, rank


def reservations(rows, s, r, d, epochs=10):
    """Propagate exact integer masses, starting with no reservations."""
    policy, rank = graph(rows)
    h = s.numerator
    den = s.denominator**3
    mask = [h**z.bit_count()*(s.denominator-h)**(3-z.bit_count()) for z in range(8)]
    redraw = [w*r.numerator for w in mask]
    copy = den*(r.denominator-r.numerator)
    demand = Q(sum(w*v for w, v in zip(mask, rank)), den)
    states = {((d, d, d), z): w for z, w in enumerate(mask)}
    sent = []
    visits = 0
    for _ in range(epochs):
        nxt = Counter()
        uses = held = 0
        for (gap, z), w in states.items():
            protected = sum(1 << i for i, g in enumerate(gap) if g < d)
            use, reserve = policy[protected, z]
            uses += w*use.bit_count()
            held += w*reserve.bit_count()
            future = tuple(0 if use >> i & 1 else min(d, g+1) for i, g in enumerate(gap))
            nxt[future, z] += w*copy
            for after in range(8):
                nxt[future, after] += w*redraw[after]
        visits += len(states)
        assert sum(states.values()) == den
        assert Q(held, den) == sum(r*(1-s)*(1-r*s)**i * sent[-1-i]
                                    for i in range(min(d, len(sent))))
        sent.append(Q(uses, den))
        den *= r.denominator * s.denominator**3
        states = nxt
    assert sum(sent)*(1+(1-s)/s*(1-(1-r*s)**d)) >= epochs*demand
    return visits


def bracket(s, lo):
    """Enclose exp(x)-1 and the integral together, allowing either sign in it."""
    def bounds(x):
        t = 1-2*s
        value = Q(0)
        term = Q(1)
        for i in range(1, 31):
            term *= x/i
            value += term*(1+t**(i-1))
        # Each omitted coefficient has absolute value at most two.
        err = 2*term*x/31/(1-x/32)
        return (1-s)*(value-err)/2, (1-s)*(value+err)/2
    left, right = Q(lo, 10**9), Q(lo+1, 10**9)
    assert bounds(left)[1] < 1 < bounds(right)[0]
    return left, right


def main():
    stats = Counter()
    for s, r in product(map(Q, ('1/4', '1/2', '2/3', '3/4')), map(Q, ('1/2','1/7','3/4'))):
        for d in (*range(8), 16, 64):
            _, _, V, z, _, _, _ = table(s, r, d)
            stats['plateau' if (1-r)*V >= z else 'reservation'] += 1
            if d <= 5:
                histories(s, r, d, stats)
    for n in range(1, 4):
        for rows in product(range(8), repeat=n):
            policy, _ = graph(rows)
            stats['graphs'] += 1
            stats['protection_checks'] += len(policy)
    for rows, s, r, d in product(((7, 7), (3, 6), (1, 6), (3, 6, 4)),
                                 map(Q, ('1/4', '1/2', '3/4')),
                                 map(Q, ('1/7', '1/2')), (0, 1, 4)):
        stats['reservation_visits'] += reservations(rows, s, r, d)
        stats['reservation_runs'] += 1
    # At s=2/3, r=3/4 the two geometric bases u^2 and p coincide.
    # Taking p*V without the cap reverses the coefficient comparison.
    _, _, V, z, (_, beta), c, eta = table(Q(2, 3), Q(3, 4), 2)
    raw = (1-beta+V/8)/beta
    assert (V/4, z, c, eta, raw) == (Q(1, 16), Q(1, 64), z, Q(1, 2), Q(23, 43))
    example = dict(pV=V/4, z=z, premium=eta, uncapped=raw)
    roots = {str(s): bracket(s, x) for s, x in
             [(Q(1, 4), 917365702), (Q(1, 2), 1306558641), (Q(3, 4), 2043791560)]}
    print(json.dumps(dict(status='pass', checks=stats, crossing_intervals=roots, cap_example=example),
                     default=str, sort_keys=True, indent=2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()

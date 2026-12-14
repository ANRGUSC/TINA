"""Exact checks for waiting, simultaneous matchings and independent exit bits."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json


def menus(graph, d):
    """One relay bit or zero (idle) for each source. Each nonzero bit unique."""
    choices = [[0] + [1 << j for j in range(d) if row >> j & 1]
               for row in graph]
    return [a for a in product(*choices)
            if len(set(a) - {0}) == sum(bool(x) for x in a)]


def graph_values(graph, d, a, c, w):
    # Success probability a/(a+c). Rank and weighted optimum by enumeration.
    options = menus(graph, d)
    matchable = {sum(m) for m in options}
    masks = range(1 << d)
    rank = [max(t.bit_count() for t in matchable if not t & ~u)
            for u in masks]
    value = [max(sum(v for v, t in zip(w, m) if t) for m in options
                 if not sum(m) & ~u) for u in masks]
    for u in matchable:
        # Check that an assignment covering u attains its maximum weight.
        assert value[u] == max(sum(v for v, t in zip(w, m) if t)
                               for m in options if sum(m) == u)
    def expected(t):
        return Q(sum(a**x.bit_count() * c**(d-x.bit_count()) * value[t & x]
                     for x in masks), (a+c)**d)
    h = max(map(expected, matchable))
    full = expected((1 << d)-1)
    assert h <= full
    if min(w) == max(w) == 1:
        assert h == Q(a*rank[-1], a+c)
    return rank, h, full


def adaptive(graph, d, a, c, r, b, E, w):
    """Maximize five signed residuals and a price over all causal trees.

    The controller gets the fresh flag immediately after the first slot.
    An action is selected before averaging fresh/copy outcomes. The state
    after each observation is (failed, tested, first set of current draw).
    These sets are known given the enhanced history. All other bits remain
    independent. Each coordinate may choose a different optimal action.
    """
    rank, h, full = graph_values(graph, d, a, c, w)
    options = menus(graph, d)
    W = max(w)
    den = (a+c)**d
    p = 1-r
    H = b*E
    # For any slot the sum of branch weights is mult.
    mult = den*r.denominator
    powers = [mult**i for i in range(H+1)]
    count = 0

    @cache
    def transitions(mode, q, seen, first, targets):
        nonlocal count
        # mode 0 initial, 1 new epoch, 2 within epoch.
        redraw = (r.denominator, r.numerator, 0)[mode]
        tests = targets | q
        out = []
        for flag, probability in [(True, redraw), (False, r.denominator-redraw)]:
            if not probability:
                continue
            prior = 0 if flag else seen
            fixed_live = prior & ~q
            now = prior | tests
            initial = tests if flag else first
            for mask in range(1 << d):
                if (mask & prior) != fixed_live:
                    continue
                k = (mask & ~prior).bit_count()
                mass = probability*(a+c)**prior.bit_count()*a**k*c**(d-prior.bit_count()-k)
                after = tests & ~mask
                skipped = (fixed_live & ~tests).bit_count()
                assert initial & ~now == 0 and after & ~now == 0
                out.append((mass, after, now, initial, skipped))
                count += 1
        assert sum(t[0] for t in out) == mult
        return out

    @cache
    def solve(t, q, seen, first):
        if t == H:
            n = q.bit_count()
            # Recovery contributes n successful exits and costs n attempts.
            return -a*n, a*n, 0, 0, 0, (a+c)*n
        mode = 0 if not t else (1 if t % b == 0 else 2)
        best = None
        for action in options:
            targets = sum(action)
            tests = q | targets
            attempts = targets.bit_count() + tests.bit_count()
            rejects = (q & targets).bit_count()
            results = [0]*6
            scale = powers[H-t-1]
            for mass, after, now, initial, B in transitions(mode, q, seen, first, targets):
                Y = tests.bit_count()-after.bit_count()
                residual = a*(attempts-rejects)-(2*a+c)*Y-c*B
                added = (now & ~initial).bit_count()
                deficit = initial.bit_count()-rank[initial]
                live_weight = sum(v for v, u in zip(w, action)
                                  if u and not u & (q | after))
                end = (t+1) % b == 0
                payment = (
                    residual, -residual,
                    (p.numerator*added if end else 0)
                      - (p.denominator*B if mode != 2 else 0),
                    ((b-1)*a**d*deficit if end else 0)-den*B,
                    live_weight-W*(added+deficit),
                    (2*a+c)*Y-a*attempts)
                future = solve(t+1, after, now, initial)
                for i, v in enumerate(payment):
                    results[i] += mass*(scale*v+future[i])
            best = results if best is None else list(map(max, best, results))
        return best

    bounds = [Q(x, powers[H]) for x in solve(0, 0, 0, 0)]
    assert bounds[:2] == [0, 0]
    assert bounds[2] <= p.numerator*d/r
    assert bounds[3] == 0  # The all-idle program has zero deficit.
    assert bounds[4] <= H*h
    assert bounds[5] <= c*d
    return dict(graph=graph, slots=H, weights=w, s=Q(a, a+c), redraw=r,
                states=solve.cache_info().currsize, outcomes=count,
                ledger_maxima=bounds[:2], additions_max=bounds[2]/p.denominator,
                deficit_max=bounds[3]/den, live_score_max=bounds[4]/H,
                terminal_saving=bounds[5]/a, cheap=h, unrestricted=full)


def main():
    supports = 0
    for graph in product(range(8), repeat=2):
        for w in ((1, 1), (1, 0), (1, 3), (2, 1)):
            for a, c in ((1, 1), (1, 2), (3, 2)):
                graph_values(graph, 3, a, c, w)
                supports += 1
    one = graph_values((3,), 2, 1, 1, (1,))[1:]
    two = graph_values((7, 7), 3, 1, 1, (1, 1))[1:]
    assert one == (Q(1, 2), Q(3, 4)) and two == (1, Q(11, 8))
    assert graph_values((7, 7), 3, 1, 1, (1, 0))[1:] == (Q(3, 4), Q(7, 8))
    rows = []
    for graph, d, w in [((3,), 2, (1,)), ((7, 7), 3, (1, 1)),
                        ((7, 7), 3, (2, 1)), ((3, 6), 3, (1, 3))]:
        for a, c, r, b, E in [(1, 1, Q(1, 2), 3, 4),
                              (1, 2, Q(1, 3), 2, 5),
                              (3, 2, Q(1, 8), 4, 3)]:
            rows.append(adaptive(graph, d, a, c, r, b, E, w))
    print(json.dumps(dict(status='pass', supports=supports, K12=one, K23=two,
                          adaptive=rows), sort_keys=True, default=str, indent=2))


if __name__ == '__main__':
    main()

"""Exact comparisons at a chosen horizon. Run with --help for options.

Uses the mixed-age report graph and the separately audited packet ledger.
A held controller can optimize deliveries, rejections or pooled cost.
No assumption that a single held policy attains all three optima.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from functools import lru_cache

from efficiency_epochs import epoch
from horizon import LANES, M, W, advance, graph, held, simple


def kernel(p):
    c, r = p.numerator, p.denominator-p.numerator
    return [[32*c*(i == j)+r*w for j,w in enumerate(W)] for i in M]


def local(E, K, scale):
    """Propagate probability mass, with relabeling by current priority."""
    mass = 32
    dist = {(0,1,x): W[x] for x in M}
    y = t = j = 0
    for n in range(E):
        nxt = defaultdict(int)
        for (q, i, x), w in dist.items():
            (z, b, m), (_, rejects, _, delivered, tx) = epoch(q, i, x, None)
            y += w*delivered
            t += w*tx
            j += w*rejects
            for a in M:
                nxt[z,b,a] += w*K[m][a]
        if n+1 < E:
            dist = nxt
            mass *= scale
            y, t, j = y*scale, t*scale, j*scale
            assert sum(dist.values()) == mass
    return F(y,mass), F(t,mass), F(j,mass)


def charges(s, K):
    """Integrate all hidden triples z→u→v→x for each new choice."""
    z, ab, a, q, i, j = s
    out = [[0]*3 for _ in LANES]
    for u,v,x in product((ab,ab+4), range(a,8,2), M):
        w = K[z][u]*K[u][v]*K[v][x]
        if not w:
            continue
        present = advance(advance(q, i, u), j, v)
        for k in LANES:
            _, (_, rejects, _, delivered, tx) = epoch(present, 1 << max(0,j), x, 1 << k)
            out[k][0] += w*delivered
            out[k][1] += w*tx
            out[k][2] += w*rejects
    return out, K[z][ab], K[z][ab+4]


@lru_cache(maxsize=1)
def stage(p):
    K, scale = kernel(p), 32*p.denominator
    states, links, levels = graph()
    return (K, scale, states, links, levels, [charges(s, K) for s in states])


def compare(E, p):
    assert E >= 1 and 0 <= p <= 1
    K, scale, states, links, levels, immediate = stage(p)
    mass = 32*scale**(E+2)

    def optimize(ycost, tcost, jcost):
        pad = 1
        val = [(0, 0, 0)]*len(states)
        for n in range(E):
            prev = val
            val = [(0, 0, 0)]*len(states)
            for i in levels[min(2, E-n-1)]:
                entries, w0, w1 = immediate[i]
                best = None
                for row, nxt in zip(entries, links[i]):
                    a,b,c,d,e,f,g,h = (prev[j] for j in nxt)
                    y,t,j = (v*pad + w0*(a[k]+b[k]+c[k]+d[k])
                             + w1*(e[k]+f[k]+g[k]+h[k]) for k,v in enumerate(row))
                    key = (ycost*y+tcost*t+jcost*j, -y, t, j)
                    if best is None or key < best:
                        best = key
                        val[i] = y,t,j
            pad *= scale
        return tuple(F(sum(W[states[i][0]]*val[i][k] for i in levels[0]), mass)
                     for k in range(3))

    rec = local(E, K, scale)
    assert rec[0] == 3*E-simple(E, p)
    delivery = optimize(-1, 0, 0)
    assert delivery[0] == 3*E-held({E}, p)[E]
    rejected = optimize(0, 0, 1)

    # Every feasible policy has Y>0. A negative optimum of T-lambda*Y
    # supplies an attainable strictly smaller ratio. At zero we are done.
    cost = delivery
    while True:
        ratio = cost[1]/cost[0]
        cost = optimize(-ratio.numerator, ratio.denominator, 0)
        assert cost[1] <= ratio*cost[0]
        if cost[1] == ratio*cost[0]:
            break
    return dict(recency=rec, held_delivery=delivery, held_rejections=rejected, held_pooled=cost)


def report(E, p):
    profiles = compare(E,p)
    rows = {}
    for name,(y,t,j) in profiles.items():
        assert y > 0 and j >= 0 and 3*E >= y+j
        rows[name] = dict(delivered=str(y), attempts=str(t), tail=str(j), setup=str(3*E-y-j),
                          delivery_fraction=str(y/(3*E)), pooled=str(t/y))
    return dict(epochs=E, copy=str(p), ages=[1,2,3], offers=3*E, profiles=rows)


def half_sweep():
    """Certify strict signs through E=31 using just six linear scores.

    Each separating price a/b proves both inequalities by evaluating the
    queue rule and minimizing b*T-a*Y over the whole held class.
    """
    K, scale, states, links, levels, entries = stage(F(1,2))
    ranges = [(1,1,13,5), (2,2,11,4), (3,3,287,100),
              (4,4,59,20), (5,7,3033,1000), (8,31,319,100)]
    signs = {}
    for lo,hi,a,b in ranges:
        pad = 1
        prev = [0]*len(states)
        for e in range(1,hi+1):
            vals = []
            for i, (rows,w0,w1) in enumerate(entries):
                best = None
                for (y,t,_), nxt in zip(rows, links[i]):
                    children = [prev[j] for j in nxt]
                    v = (pad*(b*t-a*y) + w0*sum(children[:4]) + w1*sum(children[4:]))
                    if best is None or v < best:
                        best = v
                vals.append(best)
            if e >= lo:
                remote = sum(W[states[i][0]]*vals[i] for i in levels[0])
                y,t,_ = local(e, K, scale)
                sender = b*t-a*y
                assert (remote < 0 < sender) if e < 4 else (sender < 0 < remote)
                signs[e] = "held" if e < 4 else "recency"
            prev = vals
            pad *= scale
    assert set(signs) == set(range(1,32))
    return signs


def checks():
    out = []
    for E,p in [(2,F(0)), (2,F(1)), (2,F(1,2)), (32,F(1,2))]:
        row = report(E,p)
        out.append(row)
        table = row["profiles"]
        if p == 0:
            assert table["held_delivery"]["pooled"] == "17/5"
            assert table["held_pooled"]["pooled"] == "13/4"
        elif p == 1:
            assert table["held_delivery"]["pooled"] == "355/173"
        else:
            r = table["recency"]
            assert F(r["delivered"]) > F(table["held_delivery"]["delivered"])
            assert F(r["tail"]) < F(table["held_rejections"]["tail"])
            assert (F(r["pooled"]) < F(table["held_pooled"]["pooled"])) == (E == 32)
    return dict(status="pass", examples=out, half=half_sweep())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--epochs", type=int, help="positive number of three-slot epochs")
    parser.add_argument("--copy", type=F, default=F(1,2), help="copy probability such as 1/2")
    parser.add_argument("--exact", action="store_true", help="show exact fractions as JSON")
    args = parser.parse_args()
    if args.epochs is not None and (args.epochs < 1 or not 0 <= args.copy <= 1):
        parser.error("Expected positive horizon and copy probability in [0,1]")
    if args.epochs is None:
        print(json.dumps(checks(), indent=2, sort_keys=True))
    else:
        result = report(args.epochs, args.copy)
        if args.exact:
            print(json.dumps(result, indent=2, sort_keys=True))
        else:
            print(f"{3*args.epochs} offers, p = {args.copy}, report ages 1, 2, 3")
            print(f"{'Policy':20}{'Delivered':>13}{'Tail drops':>13}{'Setup losses':>15}{'Attempts/Y':>13}")
            for name, row in result["profiles"].items():
                print(f"{name:20}{float(F(row['delivered'])):13.5f}{float(F(row['tail'])):13.5f}"
                      f"{float(F(row['setup'])):15.5f}{float(F(row['pooled'])):13.5f}")

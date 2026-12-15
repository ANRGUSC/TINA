"""Reweight the actual packet scheduler exactly, without sampling seeds."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import json

from tree_sim import Frame, EDGES, simulate

N = 7
METRICS = ('delivered', 'attempts', 'delay_sum', 'tail_drops', 'cap_drops', 'resident')
ZERO = (0,)


def add(a, b, sign=1):
    v = [0]*max(len(a), len(b))
    for i, x in enumerate(a):
        v[i] += x
    for i, x in enumerate(b):
        v[i] += sign*x
    while len(v) > 1 and not v[-1]:
        v.pop()
    return tuple(v)


def mul(a, b):
    v = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    return tuple(v)


def evaluate(poly, x):
    y = 0
    for k in reversed(poly):
        y = k + y*x
    return y


@lru_cache(None)
def weight(obs, lo, hi):
    # Unnormalized total and high-minus-low mass. x is 1-r.
    a, d, prev = (1,), ZERO, 0
    for t, ok in obs:
        d = (0,)*(t-prev) + d
        m, u = (hi+lo)/2, (hi-lo)/2
        if not ok:
            m, u = 1-m, -u
        a, d = (add(mul(a, (m,)), mul(d, (u,))),
                add(mul(d, (m,)), mul(a, (u,))))
        prev = t
    return a


def leaves(policy):
    # Use a zero completion at every prefix. Children set the next one
    # at some actually observed transmission after that prefix.
    def walk(bits, last):
        frames = []
        for t in range(N):
            y = tuple((bits >> (6*t+j)) & 1 for j in range(6))
            frames.append(Frame(1+(t == 0), y[:4], y[4:], (0,)*4))
        out = simulate(frames, policy, K=4, R=3, W=3, mode="fixed", gain=5,
                       V=1, lo=4, hi=4, reset=0, jitter=False, trace=True)
        used = []
        down = [[], []]
        for row in out["trace"]:
            t = row["t"]
            for edge, _, _, ok in row["data"]:
                j = EDGES.index(edge)
                used.append(6*t+j)
                if j >= 2:
                    down[j-2].append((t, ok))
            for relay, _, _, _ in row["beacons"]:
                used.append(6*t+4+int(relay == "B"))
        assert used == sorted(set(used)) and len(used) == out["attempts"]
        assert sum(bits >> j & 1 for j in used) == bits.bit_count()
        n = sum(j % 6 < 2 for j in used)
        k = sum(bits >> j & 1 for j in used if j % 6 < 2)
        c = sum(out["control_rx"])
        assert out["control_attempts"] == 2
        yield (n, k, c, tuple(down[0]), tuple(down[1])), out
        for j in used:
            if j > last:
                yield from walk(bits | 1 << j, j)
    yield from walk(0, -1)


def group(policy):
    rows = defaultdict(lambda: [0]*(len(METRICS)+1))
    count = 0
    for key, out in leaves(policy):
        row = rows[key]
        row[0] += 1
        count += 1
        for i, name in enumerate(METRICS, 1):
            row[i] += out[name]
    return rows, count


def expected(rows, common=False, spread=9, entry=F(49, 50), reverse=F(24, 25)):
    answer = [ZERO]*(1+len(METRICS))
    for (n, k, c, a, b), row in rows.items():
        mass = entry**k * (1-entry)**(n-k) * reverse**c * (1-reverse)**(2-c)
        poly = joint(a,b) if common else mul(weight(a, F(10-spread, 20), F(10+spread, 20)), weight(b, F(4, 5), F(19, 20)))
        for i, v in enumerate(row):
            answer[i] = add(answer[i], mul(poly, (mass*v,)))
    assert answer[0] == (1,)
    assert add(add(answer[1],answer[4]),add(answer[5],answer[6])) == (8,)
    return dict(zip(METRICS, answer[1:]))


def differences(t, q):
    # Positive = tree advantage on each coordinate.
    a, b = t['delivered'], q['delivered']
    out = {'delivery': add(a,b,-1)}
    for k in ['attempts', 'delay_sum']:
        out[k] = add(mul(a,q[k]), mul(b,t[k]), -1)
    return out


def bernstein(p):
    n = len(p)-1
    return [sum(F(comb(i,j), comb(n,j))*p[j] for j in range(i+1))
            for i in range(n+1)]


@lru_cache(None)
def joint(a,b):
    """A common redraw flag with independent fresh signs, two exits."""
    pairs = [(F(i,20), F(j,20)) for i in (1,19) for j in (16,19)]
    weights = [(F(1,4),)]*4
    events = sorted([(t,0,x) for t,x in a]+[(t,1,x) for t,x in b])
    prev = 0
    for t,edge,ok in events:
        if t > prev:
            mean = mul(add(add(*weights[:2]),add(*weights[2:])), (F(1,4),))
            weights = [add(mean, (0,)*(t-prev)+add(p, mean, -1)) for p in weights]
        weights = [mul(p,(pair[edge] if ok else 1-pair[edge],))
                   for p,pair in zip(weights,pairs)]
        prev = t
    return add(add(*weights[:2]),add(*weights[2:]))


def verdict(p):
    v = bernstein(p)
    assert all(a < b for a,b in zip(v,v[1:]))
    s = dict(bernstein=list(map(str,v)), coefficients=list(map(str,p)))
    if v[0] > 0:
        return dict(s, winner="tree")
    assert v[0] < 0 < v[-1]
    left, right = 0, 10**8
    while right-left>1:
        k = (left+right)//2
        if evaluate(p,F(k,10**8)) < 0:
            left = k
        else:
            right = k
    assert evaluate(p,F(left,10**8)) < 0 < evaluate(p,F(right,10**8))
    return dict(s, r_bracket=[str(1-F(j,10**8)) for j in (right,left)])


def example(y,r):
    v = {name:evaluate(p,1-r) for name,p in y.items()}
    d = v['delivered']
    v.update(rate=d/N, price=v['attempts']/d, delay=v['delay_sum']/d)
    return {key:round(float(x),7) for key,x in v.items()}


def verify_inputs(signs):
    # The Lean theorem assumes these exact integer lists. Compare every
    # entry and the positive scale, not just the two endpoints.
    from pathlib import Path
    import re
    source = (Path(__file__).resolve().parents[2] / "lean/Sea/TreeCross.lean").read_text()
    for name,key in (("delivery","delivery"),("price","attempts"),("delay","delay_sum")):
        scale = int(re.search(r"def "+name+r"Scale : Int := (\d+)", source)[1])
        block = re.search(r"def "+name+r" : List Int :=\s*\[([^]]+)\]", source)[1]
        assert scale > 0
        assert [F(int(x),scale) for x in block.split(',')] == list(map(F,signs[key]['bernstein']))


if __name__ == '__main__':
    data = [group(p) for p in ('tree','local')]
    assert [n for _,n in data] == [17700,4563]
    result = {}
    for common in (False, True):
        t,q = (expected(m,common=common) for m,_ in data)
        if not common:
            saved = t,q
        else:
            for z in (0,1):
                for policies in zip(saved,(t,q)):
                    for name in METRICS:
                        assert len({evaluate(y[name],z) for y in policies}) == 1
        tests = {k:verdict(p) for k,p in differences(t,q).items()}
        checks = [(F(1,5),[1,1,1]),(F(1,2),[1,-1,1]),(F(4,5),[-1,-1,1])]
        for r,signs in checks:
            assert all(s*evaluate(p,1-r)>0 for s,p in zip(signs,differences(t,q).values()))
        result['common' if common else 'independent'] = dict(
            signs=tests, metrics=[{k:list(map(str,v)) for k,v in y.items()} for y in (t,q)],
            samples={str(r):[example(y,r) for y in (t,q)] for r,_ in checks})
    assert result["independent"] == result["common"]
    verify_inputs(result['independent']['signs'])
    # Same stationary mean and autocorrelation at every lag, smaller contrast on AD.
    quiet = [expected(m,spread=1) for m,_ in data]
    signs = {name:bernstein(p) for name,p in differences(*quiet).items()}
    assert max(signs['delivery']) < -F(35,100)
    assert max(signs['attempts']) < -F(69,10)
    assert min(signs['delay_sum']) > F(36,10)
    comparison = {name:list(map(str,v)) for name,v in signs.items()}
    print(json.dumps(dict(low_contrast=comparison, outcome_counts=[n for _,n in data], clocks=result), sort_keys=True))

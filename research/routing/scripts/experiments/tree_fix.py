"""Exact controls for a pair and conflict star, report ages (0, h, ..., h)."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json
from math import gcd, prod


@cache
def run(x, q, action):
    """Serve all selected reliable entrances, then every occupied exit, twice."""
    old = q.bit_count()
    opp = admitted = attempts = 0
    receipts = []
    for a in action:
        opp += (x & a).bit_count()
        admitted += (a & ~q).bit_count()
        attempted = q | a
        attempts += a.bit_count() + attempted.bit_count()
        receipts.append(attempted & x)
        q = attempted & ~x
    attempts += q.bit_count() - old
    return q, tuple(receipts), opp, admitted, attempts


def build(d, h, mode, clock="common"):
    assert h in (0,1,2) and d in (2,3) and clock in ("common","independent")
    assert mode in ("reports","ack","live") and (mode != "live" or h == 0)
    # The centre is bit 0. A mask is an exit set. Belief entries are
    # (pending past leaf bits, current mask, full relays, integer weight).
    m = 1 << d
    masks = range(m)
    kernel = [[(1 + m*(x == y) if clock == "common"
                else 3**(d - (x ^ y).bit_count())) for y in masks] for x in masks]
    k = sum(kernel[0])
    assert all(sum(row) == k for row in kernel)
    menu = [0, 1] + list(range(2, m, 2))
    actions = list(product(menu, repeat=2)) if mode == "live" else [(a, a) for a in menu]
    states = []
    ids = {}

    def intern(hist):
        g = gcd(*hist.values())
        belief = tuple((*s, w // g) for s, w in sorted(hist.items()))
        if belief not in ids:
            ids[belief] = len(states)
            states.append(belief)
        return ids[belief]

    def collect(groups):
        edges = Counter()
        for hist in groups.values():
            edges[intern(hist)] += sum(hist.values())
        return dict(edges)

    groups = defaultdict(Counter)
    for path in product(masks, repeat=h+1):
        obs = path[0], tuple(y & 1 for y in path[1:])
        z = path[-2] & ~1 if h == 2 else 0
        w = prod(kernel[x][y] for x,y in zip(path, path[1:]))
        groups[obs][z, path[-1], 0] += w
    init = collect(groups)
    assert sum(init.values()) == m * k**h
    rows = []
    # intern() adds all newly reached posteriors to the tail of this list.
    for belief in states:
        row = []
        for a in actions:
            groups = defaultdict(Counter)
            o = n = c = 0
            for z,x,q,w in belief:
                q1, receipt, v, u, t = run(x,q,a)
                o += w*v
                n += w*u
                c += w*t
                for y,p in enumerate(kernel[x]):
                    report = y if h == 0 else (y & 1, x & ~1 if h == 1 else z)
                    obs = (report, receipt) if mode == "ack" else report
                    groups[obs][x & ~1 if h == 2 else 0, y, q1] += w*p
            edges = collect(groups)
            den = sum(edges.values())
            assert den == k*sum(w for z,x,q,w in belief)
            # The last coordinate clears all preceding denominators.
            row.append((k*o, k*n, -k*c, edges, den))
        rows.append(row)
    return states, actions, rows, init


def evaluate(rows, which, field):
    """Solve (I-P)u+g=f with u[0]=0. Replace its column by gain g."""
    size = len(rows)
    matrix = []
    for i, (row, a) in enumerate(zip(rows, which)):
        data = row[a]
        edges, den = data[-2:]
        line = Counter({i: den})
        line.subtract(edges)
        line[0] = den
        line[size] = data[field]
        matrix.append({j: x for j,x in line.items() if x})
    for j in range(size):
        pivot = min((i for i in range(j,size) if matrix[i].get(j)), key=lambda i: len(matrix[i]))
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        base = matrix[j]
        for i in range(j+1, size):
            line = matrix[i]
            if j in line:
                c = gcd(base[j],line[j])
                a,b = base[j] // c, line[j] // c
                new = {k: a*line.get(k,0) - b*base.get(k,0) for k in base.keys() | line.keys()}
                c = gcd(*new.values())
                matrix[i] = {k:v//c for k,v in new.items() if v}
    u = [Q(0)]*size + [Q(-1)]
    for i in reversed(range(size)):
        line = matrix[i]
        u[i] = -sum(x*u[j] for j,x in line.items()) / line[i]
    g, u[0] = u[0], Q(0)
    for i, (row,a) in enumerate(zip(rows,which)):
        data = row[a]
        assert (g + u[i])*data[-1] == data[field] + sum(w*u[j] for j,w in data[-2].items())
    return g, u[:-1]


def certify(rows, field, allowed=None):
    if allowed is None:
        allowed = [list(range(len(row))) for row in rows]
    # Integer value iteration only suggests a policy. The rational checks
    # below prove its optimality without a convergence or precision assumption.
    scale = 10**14
    val = [0]*len(rows)
    for _ in range(500):
        new = []
        which = []
        for row, actions in zip(rows,allowed):
            def score(a):
                data = row[a]
                return (scale*data[field] + sum(w*val[j] for j,w in data[-2].items())) // data[-1]
            results = [(a,score(a)) for a in actions]
            best = max(v for a,v in results)
            which.append(next(a for a,v in results if v >= best - 10000))
            new.append(best)
        new = [x-new[0] for x in new]
        if max(abs(v-w) for v,w in zip(val,new)) < 100:
            break
        val = new
    g, u = evaluate(rows, which, field)
    tight = []
    for i, (row,actions) in enumerate(zip(rows,allowed)):
        zero = []
        for a in actions:
            data = row[a]
            slack = (g+u[i])*data[-1] - data[field] - sum(w*u[j] for j,w in data[-2].items())
            assert slack >= 0, (i, a, slack)
            if not slack:
                zero.append(a)
        assert which[i] in zero
        tight.append(zero)
    return g/2, tight, u


def two_epochs(rows, init):
    """Two lexicographic objectives. Price includes terminal drain."""
    val = [(Q(0),)*4]*len(rows)
    for _ in range(2):
        new = []
        for row in rows:
            candidates = []
            for o,n,c,edges,den in row:
                candidates.append(tuple((x+sum(w*val[j][field] for j,w in edges.items()))/den
                                        for field,x in enumerate((o,n,n,c))))
            new.append(max(pair[:2] for pair in candidates) +
                       max(pair[2:] for pair in candidates))
        val = new
    o, a, d, c = (sum(w*val[j][field] for j,w in init.items()) / (4*sum(init.values()))
                  for field in range(4))
    return o, a, d, -c/d


def classes(rows, init, policy):
    """Find every closed communicating class reachable with positive probability."""
    edges = [row[a][-2] for row,a in zip(rows,policy)]

    def closure(start):
        seen = set(start)
        stack = list(seen)
        while stack:
            for j in edges[stack.pop()]:
                if j not in seen:
                    seen.add(j)
                    stack.append(j)
        return seen

    reach = closure(init)
    forward = {i:closure([i]) for i in reach}
    closed = {tuple(sorted(c)) for i,c in forward.items() if all(i in forward[j] for j in c)}
    assert closed
    return sorted(closed)


def safe(states, actions, rows, reference):
    """Remove states lacking a common zero-slack command staying in the set."""
    good = [[j for j,a in enumerate(actions) if all(a in reference[x,q] for z,x,q,w in b)]
            for b in states]
    survivors = set(range(len(states)))
    counts = [len(survivors)]
    while True:
        nxt = {i for i in survivors if any(rows[i][a][-2].keys() <= survivors for a in good[i])}
        if nxt == survivors:
            return counts
        survivors = nxt
        counts.append(len(nxt))


def simple_policy(d, clock, states, actions, rows, init, tight):
    """Use current centre alone on the pair. Add aggregate exits on the star."""
    policy = []
    for b in states:
        q = b[0][2]
        assert all(q1 == q for z,x,q1,w in b)
        up = b[0][1] & 1
        centre = bool(up)
        if d == 3:
            # At age 1 on a common clock this posterior is fair exactly when
            # the centre changed. The controller observes both centre bits.
            change = (clock == "common" and
                      2*sum(w for z,x,q1,w in b if x & 2) == sum(w for z,x,q1,w in b))
            centre = (q>>1).bit_count() > (q & 1) if up else q == 6 and not change
        a = 1 if centre else (1 << d) - 2
        policy.append(actions.index((a,a)))
        for z,x,q1,w in b:
            after, obs, *_ = run(x,q1,(a,a))
            # Reconstruct both counts from a single number, including old residents.
            exits = sum(o.bit_count() for o in obs)
            after_centre = int(not up and bool((q | a) & 1))
            centre_exits = int(up) * (2 if centre else q & 1)
            after_leaves = ((q>>1).bit_count() - (exits-centre_exits) if centre
                            else d-1-(exits-centre_exits)//2)
            assert (after_centre, after_leaves) == (after & 1, (after>>1).bit_count())
    recurrent = classes(rows, init, policy)
    assert all(policy[i] in tight[i] for component in recurrent for i in component)
    info = {"closed_sizes": list(map(len, recurrent))}
    if d == 3:
        for key in ("idle_full_pair", "omit_one"):
            modified = []
            for b, idx in zip(states,policy):
                q = b[0][2]
                a = actions[idx][0]
                if key == "idle_full_pair" and a == 6 and q & 6 == 6:
                    a = 0
                if key == "omit_one" and q in (2,4):
                    a &= ~q
                # Only full coordinates may be removed, preserving next queues.
                assert actions[idx][0] ^ a == (actions[idx][0] ^ a) & q
                modified.append(actions.index((a,a)))
            y = evaluate(rows, modified, 1)[0]/2
            c = -evaluate(rows, modified, 2)[0]/2
            info[key] = dict(deliveries=y,attempts=c,price=c/y)
    return info


def two_classes(states, rows, init):
    """Common pair, h=2. Demonstrate distinct classes under one stationary rule."""
    policy = []
    for b in states:
        # Conditional on the last leaf being down, a fair current leaf
        # characterizes a change of centre on the common clock.
        up = b[0][1] & 1
        changed = (2*sum(w for z,x,q,w in b if not z and x & 2) ==
                   sum(w for z,x,q,w in b if not z))
        prev = up ^ changed
        choose_leaf = any(q & 2 for z,x,q,w in b) or (not prev and not b[0][2] & 1)
        policy.append(2 if choose_leaf else 1-up)
    components = classes(rows, init, policy)
    assert [len(c) for c in components] == [12,12]
    assert sum(w for i,w in init.items() if policy[i] == 2)*2 == sum(init.values())
    gains = []
    for component in components:
        renumber = {j:i for i,j in enumerate(component)}
        block = []
        for i in component:
            o,n,c,edges,den = rows[i][policy[i]]
            block.append([(o,n,c,{renumber[j]:w for j,w in edges.items()},den)])
        gains.append(evaluate(block,[0]*len(block),1)[0]/2)
    assert sorted(gains) == [Q(1,16),Q(1,2)]
    return sorted(gains)


def experiment(d, clock):
    results = {}
    live = {}
    for name, h, mode in (("live",0,"live"), ("held_live",0,"reports"),
                          ("age1",1,"reports"), ("age1_ack",1,"ack"),
                          ("age2",2,"reports"), ("age2_ack",2,"ack")):
        states, actions, rows, init = build(d,h,mode,clock)
        finite = two_epochs(rows,init)
        y, tight, _ = certify(rows,1)
        negative, cheapest, _ = certify(rows,2,tight)
        opp, _, _ = certify(rows,0)
        policy = [acts[0] for acts in cheapest]
        recurrent = classes(rows,init,policy)
        result = dict(states=len(states), closed_sizes=list(map(len,recurrent)),
                      two_epochs=finite, opportunities=opp, deliveries=y,
                      attempts=-negative, price=-negative/y)
        if h == 0:
            live[name] = {(b[0][1],b[0][2]):{actions[j] for j in tight[i]}
                          for i,b in enumerate(states)}
        if clock == "common" and d == 2 and name == "held_live":
            assert live[name][0,2] == {(1,1)} and live[name][2,2] == {(2,2)}
        if clock == "common" and d == 3 and name == "age1":
            # A change to an up centre makes the leaves fair. Two queue
            # states with identical forecasts require different commands.
            witnesses = {b[0][2]:{actions[j] for j in tight[i]}
                         for i,b in enumerate(states)
                         if tuple((x,w) for z,x,q,w in b) == ((1,1),(3,1),(5,1),(7,1))}
            assert witnesses[0] == {(6,6)} and witnesses[2] == {(1,1)}
        if name != "live":
            result["safe"] = {key:safe(states,actions,rows,ref) for key,ref in live.items()}
            for key,counts in result["safe"].items():
                assert counts[-1] == (len(states) if key == name else 0)
        if name == "age1":
            result["simple_policy"] = simple_policy(d,clock,states,actions,rows,init,cheapest)
        if d == 2 and clock == "common" and name == "age2":
            result["split_policy_rates"] = two_classes(states,rows,init)
        results[name] = result
    for field in ("opportunities","deliveries","attempts","price"):
        same = ["age1_ack","age2_ack"] + (["age2"] if d == 2 else [])
        assert all(results[name][field] == results["age1"][field] for name in same)
    assert results["age1"]["two_epochs"] == results["age1_ack"]["two_epochs"]
    if d == 3:
        for key in (["omit_one","idle_full_pair"] if clock=="common" else ["omit_one"]):
            witness = results["age1"]["simple_policy"][key]
            assert witness["deliveries"] > results["age2"]["deliveries"]
            assert witness["price"] < results["age2"]["price"]
    return results


def main():
    result = {clock:{label:experiment(d,clock) for label,d in (("pair",2),("star",3))}
              for clock in ("common","independent")}
    # Finite-horizon regressions from age_robust.solve. Columns are
    # opportunities, deliveries at best opportunities, deliveries and price.
    pair = result["common"]["pair"]
    star = result["common"]["star"]
    for model, name, expected in (
            (pair, "live", "3/4 115/128 115/128 266/115"),
            (pair, "age1", "3/4 53/64 111/128 95/37"),
            (pair, "age2", "3/4 53/64 217/256 1117/434"),
            (pair, "age2_ack", "3/4 53/64 111/128 95/37"),
            (star, "live", "9/8 11/8 719/512 1738/719"),
            (star, "age2", "33/32 10425/8192 5243/4096 31963/10486"),
            (star, "age2_ack", "2141/2048 5301/4096 10775/8192 33051/10775")):
        assert model[name]["two_epochs"] == tuple(map(Q,expected.split()))
    assert star["age1"]["simple_policy"]["idle_full_pair"]["price"] == Q(5823,1763)
    assert result["independent"]["star"]["age1"]["simple_policy"]["omit_one"]["price"] == Q(31319,9427)
    print(json.dumps(result,default=str,sort_keys=True,indent=2))


if __name__ == "__main__":
    main()

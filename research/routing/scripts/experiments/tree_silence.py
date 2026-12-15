"""Audit retained-count shutdown and two ways to prevent it. No RNG in the proofs."""
from itertools import product
import json

from tree_kernel import Estimate, choose_queue
from tree_sim import Frame, simulate


def stopped(x,k,v):
    return 10*k <= v*x.e


def failures(w,g,k,v):
    x = Estimate(W=w,gain=g)
    out = [x.e]
    while not stopped(x,k,v):
        x.data(0)
        out.append(x.e)
        assert len(out) <= 1+max(w,(10*k+v*g-1)//(v*g))
    return out


def bounds():
    count = 0
    for w,g,k,v in product((1,2,5,9),(1,2,5,10),(4,8,16,35),(1,2,3)):
        bound = len(failures(w,g,k,v))-1+w-1
        # All kinds of partial windows, including a completed retained one.
        for n in range(w+2):
            for s in range(0, n+1 if n<w else 1):
                for e in (10,23,40,80):
                    x = Estimate(W=w,gain=g,e=e)
                    x.n, x.s = n,s
                    for _ in range(bound):
                        if stopped(x,k,v):
                            break
                        x.data(0)
                    assert stopped(x,k,v)
                    assert all(choose_queue(q,[0],[x.e],v) is None for q in (1,k))
                    count += 1
    return count


def refresh():
    x = Estimate(e=65535)
    x.quality = 0
    n = 0
    while x.e != 10 or x.quality < 241:
        for _ in range(x.B):
            n += 1
            x.hear(n)
    assert (n,x.e,x.quality) == (267,10,241)
    return n


def fixture(policy,mode,cap):
    # No exit can succeed for 512 frames, then all links are good.
    frames = tuple(Frame(1, (1,1,int(t>=512),int(t>=512)),(1,1),(0,)*4)
                   for t in range(1024))
    kw = dict(lo=8,hi=8,jitter=False,reset=0,mode=mode,R=cap)
    before = simulate(frames[:512],policy,**kw)
    after = simulate(frames,policy,**kw)
    if mode == 'retain' and policy != 'tree':
        assert before['tx'] == after['tx']
        assert all(15 <= n <= 16 for n in after['tx'][2:])
        assert min(before['end'][1:]) >= 14
        assert min(after['end_estimates'][2:]) >= 76
        assert all(10*q <= 2*e for q,e in zip(after['end'][1:],after['end_estimates'][2:]))
        assert after['delivered'] == 0
    else:
        assert after['delivered'] > 0
    return [after['tx'][2:],after['delivered'],after['control_attempts']]


def witness():
    out = {}
    for policy in ('tree','local','full'):
        for mode in ('retain','fixed'):
            for cap in (1,5,30):
                out[f'{policy}/{mode}/{cap}'] = fixture(policy,mode,cap)
    return out


if __name__ == '__main__':
    trace = failures(5,1,16,2)
    assert (len(trace), trace[-2:]) == (17, [76,84])
    print(json.dumps(dict(prefix_checks=bounds(), failures=trace,
                          good_beacons=refresh(), paired=witness()),sort_keys=True))

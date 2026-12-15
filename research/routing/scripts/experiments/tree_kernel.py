"""Shared integer estimators, local decisions and control clocks.

The retained-counter option follows data updates in TinyOS 4bitle/LinkEstimatorP.
No overflow, neighbor eviction, congestion override or queue read over the air.
"""
from dataclasses import dataclass, field
from random import Random
import json


@dataclass
class Estimate:
    e: int = 10
    W: int = 5
    gain: int = 1
    mode: str = 'retain'
    failure: int = 50
    B: int = 3
    n: int = field(default=0, init=False)
    s: int = field(default=0, init=False)
    heard: int = field(default=0, init=False)
    quality: int = field(default=250, init=False)
    last: int = field(default=0, init=False)

    def __post_init__(self):
        if not (self.W >= 1 and 0 <= self.gain <= 10 and self.B >= 1
                and self.failure >= 10 and self.e >= 10
                and self.mode in ('retain', 'fixed', 'legacy')):
            raise ValueError('invalid estimator')
        if self.mode == 'legacy' and (self.W != 1 or self.failure != 50):
            raise ValueError('legacy requires W=1 and failure=50')

    def blend(self, sample):
        self.e = ((10 - self.gain) * self.e + self.gain * sample) // 10

    def clear(self):
        self.n = self.s = 0

    def data(self, ok):
        """One own-link ACK. Only a failed retained window keeps its counters."""
        self.n += 1
        self.s += int(ok)
        if self.n < self.W:
            return False
        if self.s:
            self.blend(10*self.n // self.s)
        elif self.mode == 'retain':
            self.blend(10*self.n)
            return True
        else:
            self.blend(self.failure)
        self.clear()
        return True

    def hear(self, seq):
        """Warm reciprocal proxy, no counter wrap or neighbor eviction."""
        span = seq - self.last
        if span <= 0:
            raise ValueError('messages must be numbered from one, in order')
        self.heard += 1
        if span < self.B:
            return False
        sample = 250*self.heard // span
        self.quality = ((10-self.gain)*self.quality+self.gain*sample)//10
        etx = 2500//self.quality if self.quality >= 10 else 65535
        self.blend(etx)
        self.last, self.heard = seq, 0
        return True


def choose_tree(costs, parent, margin=15, inclusive=False):
    """Composed integer path costs. Do not switch on an exact tie."""
    best = min(range(len(costs)), key=costs.__getitem__)
    gap = costs[parent]-costs[best]
    return best if gap > margin or (inclusive and gap == margin > 0) else parent


def choose_queue(q, reports, costs, V=2, tie=0):
    """Positive differential less penalty, weighted by reciprocal ETX."""
    best, num, den = None, 0, 1
    for i in [tie] + [j for j in range(len(costs)) if j != tie]:
        a = 10*(q-reports[i])-V*costs[i]
        if a*den > num*costs[i]:
            best, num, den = i, a, costs[i]
    return best


class Timer:
    """Call due on consecutive frames, following any reset at that frame."""
    def __init__(self, lo, hi, seed, jitter=True):
        if not 1 <= lo <= hi:
            raise ValueError('invalid clock')
        self.lo, self.hi, self.jitter = lo, hi, jitter
        self.rng = Random(seed)
        self.reset(0)

    def schedule(self, t, interval):
        self.interval, self.end = interval, t+interval
        self.at = t+(self.rng.randrange(interval//2, interval) if self.jitter else interval-1)

    def reset(self, t):
        self.schedule(t, self.lo)

    def due(self, t):
        if t == self.end:
            self.schedule(t, min(2*self.interval, self.hi))
        return t == self.at


def checks():
    out = {}
    for mode in ('legacy','retain','fixed'):
        e = Estimate(mode=mode, W=1 if mode=='legacy' else 5)
        trace = [e.e]
        for ok in [0]*9 + [1]:
            e.data(ok)
            trace.append(e.e)
        out[mode] = trace
    assert out['legacy'][:7] == [10,14,17,20,23,25,27]
    assert out['retain'] == [10,10,10,10,10,14,18,23,28,34,40]
    assert out['fixed'][-1] == 17
    assert choose_tree([27,12],0) == 0 and choose_tree([27,12],0,15,True) == 1
    assert choose_queue(3,[0,0],[14,12]) == 1
    assert choose_queue(2,[0],[10]) is None
    e = Estimate()
    for seq in [1,3,6]:
        e.hear(seq)
    assert e.quality == 225 and e.e == 10
    timer = Timer(2,8,123,False)
    assert [i for i in range(22) if timer.due(i)] == [1,5,13,21]
    return dict(status='pass', traces=out)


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))

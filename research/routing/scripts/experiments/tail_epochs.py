"""One redraw gives a uniform exponential moment, even with all past masks."""
from fractions import Fraction as F
from itertools import permutations, product
import json

W = (1,5,5,5,5,5,5,1)
LANES = (1,2,4)
MASKS = range(8)
T = F(9,8)


def packet(initial, q, order, x):
    """Return drops plus terminal blocked-route credit. Lanes are bits."""
    old = initial
    d = 0
    for _ in range(3):
        if q & old and q != 7:
            old = next(i for i in order if not q & i)
            d += 1
        else:
            d += int(bool(q & old))
            q |= old
        order = sorted(order, key=lambda i: not i & q)
        q &= ~x
    return d + int(not old & x)


def moment(row):
    return sum(w * T**v for w, v in zip(W, row))/sum(W)


def check():
    assert __debug__ and sum(W) == 32
    # In a redraw, use the held lower bound after charging its new
    # free capacity on a dead mask. The old credit covers a full sender.
    rows = []
    for old, q, order, action in product(LANES, MASKS, permutations(LANES), LANES):
        row = tuple(packet(old, q, order, x) - int(bool(q & old))
                    - 2*int(bool(x and not action & x)) for x in MASKS)
        assert sum(w*v for w, v in zip(W, row)) <= -8
        rows.append(row)
    worst = max(map(moment, rows))
    assert len(rows) == 432 and worst == F(81815,82944)
    first = moment([packet(1, 0, LANES, x) - int(bool(x and not x & 1)) for x in MASKS])
    assert first == F(1) + F(1,32) * (T*T-1 + 5*(T-1))
    def boundary(r):
        k = 1
        while first*(1-r+r*worst)**(k-1) >= F(1,20):
            k += 1
        return k
    return dict(status="pass", rows=len(rows), base=str(T), first=str(first), worst=str(worst),
                sufficient_for_five_percent={str(r): boundary(r) for r in (F(1),F(1,2),F(1,4),F(1,10))})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(json.dumps(check(), sort_keys=True))

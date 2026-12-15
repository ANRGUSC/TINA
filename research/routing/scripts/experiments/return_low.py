"""A mandatory retry can be worth more than a known success."""
from fractions import Fraction as Q
import json


def main():
    d, s, price = 190, Q(19, 20), Q(1, 60)
    q = 1 - s
    c = q - s * price
    assert c == Q(41, 1200)
    counts = 0

    def best(f, l):
        """Two slots, k opening sends, m additional labels, all k repeated."""
        nonlocal counts
        top, rows = None, []
        for k in range(l + 1):
            reach = q**f * s**k
            # Score = price*(k + m/2) - f - c*(f+k+reach*m).
            base = price * k - f - c * (f + k)
            added = price / 2 - c * reach
            for m in range(l - k + 1):
                counts += 1
                score = base + added * m
                if top is None or score > top:
                    top, rows = score, [(k, m)]
                elif score == top:
                    rows.append((k, m))
        return top, rows

    assert best(0, d) == (0, [(0, 0)])
    assert best(0, d - 1) == (0, [(0, 0)])
    failure, schedules = best(1, d - 1)
    assert failure == Q(5231, 24000) and schedules == [(0, d - 1)]
    unmarked = q * failure
    assert failure > unmarked > 0

    # Wait on the single resident, then use the other 189 when it agrees.
    # On the fresh transition the number tested is 1 or 190.
    tested = s * 1 + q * d
    lower = price * (d - 1) / 2 - 1 - q * tested / s
    assert lower == Q(1, 40) and q * lower == Q(1, 800)
    print(json.dumps({
        "relays": d, "success": str(s), "slope": str(price),
        "slot_count_pairs": counts,
        "two_rounds": {"failed": str(failure), "unmarked": str(unmarked), "live": "0"},
        "stationary_lower_bounds": {"failed": str(lower), "unmarked": str(q * lower)},
        "stationary_value_all_live": "0"
    }, indent=2))


if __name__ == "__main__":
    main()

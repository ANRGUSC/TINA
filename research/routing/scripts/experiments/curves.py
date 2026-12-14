"""Draw the two paid-switch comparisons with exact samples and certified crossings.

Run with --output PATH to write an SVG or --verify-plot to test the checked-in
figure byte for byte. Only the final drawing coordinates and labels are rounded.
"""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
from xml.sax.saxutils import escape

import persistence
import relay_hold as relay


PLOT = Path(__file__).resolve().parents[2] / "persistence.svg"
INTERVALS = 128
OBJECTIVES = ("drops", "ratio_rule", "ratio_floor")


def sample(data, p):
    """Price every action at p before optimizing either objective."""
    a, b = p.numerator, p.denominator
    w = [a**k * (b-a)**(4-k) for k in range(5)]
    mass = 32**5 * b**4

    def dot(coeff):
        return sum(x * y for x, y in zip(w, coeff))

    # Only the last two columns of the packet ledger enter these objectives.
    tree = [[[[(0, 0, 0, 0, 0, dot(y), dot(t)) for y, t in cell]
              for cell in branch] for branch in root] for root in data]
    loss, ratio, steps = relay.optimize(lambda key: relay.solve(tree, key))
    assert steps[-1][1] == 0
    # Stationary pair masses give affine counts for the fixed per-slot rule.
    # queue_endpoints checks these counts and both optimality certificates.
    deliveries = 4928 + 480*p
    return (p, 6 - Fraction(loss[relay.Y], mass), 6 - deliveries/1024,
            relay.pooled(ratio), (14192 + 560*p)/deliveries, Fraction(5, 2))


def curves():
    persistence.queue_endpoints()
    data = persistence.payoffs()
    roots = {}
    for key in OBJECTIVES:
        proof = persistence.certify(data, key)
        lo, hi = map(Fraction, proof["root_interval"])
        assert round(lo, 3) == round(hi, 3)
        roots[key] = (lo + hi)/2
    # Add near-exact crossing locations to a uniform grid, so the plotted
    # line segments meet the markers even for steep or curved trajectories.
    grid = {Fraction(i, INTERVALS) for i in range(INTERVALS + 1)}
    points = [sample(data, p) for p in sorted(grid.union(roots.values()))]
    for p, drops, queue, ratio, local, floor in points:
        for name, gap in zip(OBJECTIVES, (drops-queue, ratio-local, ratio-floor)):
            if p == roots[name]:
                assert abs(gap) < Fraction(1, 10**10)
            else:
                assert (roots[name]-p)*gap > 0
    return points, roots


INK, MUTED, GRID = "#142b40", "#455e72", "#d5dfe5"
HELD, RULE, QUEUE = "#005eaa", "#aa4907", "#73478d"
SHADE = "#e6f3fc"
LEFT, RIGHT = 92, 910


def draw(points, roots):
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="960" height="1040" '
           'viewBox="0 0 960 1040" role="img" aria-labelledby="title desc">',
           '<title id="title">When do delayed reports beat current queues?</title>',
           '<desc id="desc">The held minimum falls below the local rule for pooled '
           'attempts per delivery near p = 0.445 and below the queue minimum near '
           '0.671. For drops the local rule is optimal among queue policies, and '
           'the held minimum becomes lower near 0.946.</desc>',
           '<rect width="960" height="1040" fill="white"/>',
           '<g font-family="Arial, Liberation Sans, DejaVu Sans, sans-serif">']

    def label(x, y, text, size=20, color=INK, anchor="start", bold=False):
        weight = "bold" if bold else "normal"
        svg.append(f'<text x="{x:.2f}" y="{y:.2f}" fill="{color}" '
                   f'font-size="{size}" text-anchor="{anchor}" '
                   f'font-weight="{weight}">{escape(text)}</text>')

    def line(x1, y1, x2, y2, color=GRID, width=1):
        svg.append(f'<path d="M{x1:.2f} {y1:.2f} L{x2:.2f} {y2:.2f}" '
                   f'stroke="{color}" stroke-width="{width}"/>')

    def x(p):
        return LEFT + (RIGHT - LEFT)*float(p)

    def panel(top, bottom, low, high, step, crossing):
        def y(v):
            return bottom - (bottom-top)*(float(v)-low)/(high-low)

        start = x(roots[crossing])
        svg.append(f'<rect x="{start:.2f}" y="{top}" width="{RIGHT-start:.2f}" '
                   f'height="{bottom-top}" fill="{SHADE}"/>')
        for i in range(round((high-low)/step)+1):
            value = low + i*step
            line(LEFT, y(value), RIGHT, y(value), GRID if i else MUTED)
            label(LEFT-15, y(value)+7, f"{value:.1f}", 19, MUTED, "end")
        for i in range(6):
            u = x(i/5)
            line(u, bottom, u, bottom+6, MUTED)
            label(u, bottom+30, f"{i/5:g}", 19, MUTED, "middle")
        return y

    def plot(column, y, color, dashed=False):
        coords = " ".join(f"{x(row[0]):.2f},{y(row[column]):.2f}" for row in points)
        dash = ' stroke-dasharray="10 8"' if dashed else ''
        svg.append(f'<polyline points="{coords}" fill="none" stroke="{color}" '
                   f'stroke-width="4" stroke-linejoin="round" stroke-linecap="round"{dash}/>')

    def marker(key, column, y, end, side):
        p = roots[key]
        row = next(row for row in points if row[0] == p)
        u, v = x(p), y(row[column])
        line(u, v, u, end, MUTED, 1.5)
        line(u, end, u+side*15, end, MUTED, 1.5)
        svg.append(f'<circle cx="{u:.2f}" cy="{v:.2f}" r="6.5" '
                   f'stroke="{INK}" stroke-width="3" fill="white"/>')
        label(u+side*23, end+7, f"p ≈ {float(p):.3f}", 21, INK,
              "start" if side > 0 else "end", True)

    label(44, 53, "When do delayed reports beat current queues?", 34, bold=True)
    label(44, 88, "Delayed reports guide three-slot route choices. Queue policies can act every slot.", 21, MUTED)
    label(44, 117, "Each change consumes the current offer. Lower values are better.", 21, MUTED)

    label(44, 171, "Mean drops per six offers", 25, bold=True)
    drops = panel(194, 464, 0.5, 2.5, 0.5, "drops")
    plot(2, drops, RULE)
    plot(1, drops, HELD)
    label(134, 285, "Held minimum", 21, HELD, bold=True)
    label(134, 426, "Queue minimum = local rule", 21, RULE, bold=True)
    marker("drops", 2, drops, 315, -1)

    label(44, 552, "Pooled attempts per delivery", 25, bold=True)
    attempts = panel(575, 855, 2.0, 3.4, 0.2, "ratio_floor")
    plot(5, attempts, QUEUE, dashed=True)
    plot(4, attempts, RULE)
    plot(3, attempts, HELD)
    label(208, 602, "Held minimum", 21, HELD, bold=True)
    label(134, 720, "Local rule", 21, RULE, bold=True)
    label(134, 802, "Queue minimum = 5/2", 21, QUEUE, bold=True)
    marker("ratio_rule", 4, attempts, 597, 1)
    marker("ratio_floor", 5, attempts, 798, -1)

    label(501, 927, "Persistence p  ·  Probability of copying the previous exit mask",
          21, INK, "middle", True)
    line(44, 951, 916, 951)
    svg.append(f'<rect x="44" y="972" width="22" height="19" fill="{SHADE}" stroke="#96bfdc"/>')
    label(80, 989, "Shading shows where the held minimum beats the queue minimum.", 20, MUTED)
    label(44, 1019, "The minima can use different policies. Sending only the last offer can achieve 5/2.", 20, MUTED)
    return "\n".join([*svg, "</g>", "</svg>", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=PLOT)
    parser.add_argument("--verify-plot", action="store_true",
                        help="compare the SVG without writing it")
    args = parser.parse_args()
    points, roots = curves()
    artifact = draw(points, roots).encode("utf-8")
    if args.verify_plot:
        if args.output.read_bytes() != artifact:
            raise SystemExit(f"Figure differs from computed SVG at {args.output}")
    else:
        args.output.write_bytes(artifact)
    print(json.dumps({"sha256": sha256(artifact).hexdigest(),
                      "uniform_samples": INTERVALS + 1,
                      "crossings": {k: f"{float(v):.6f}" for k, v in roots.items()}},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

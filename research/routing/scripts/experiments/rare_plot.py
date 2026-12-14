"""Two views of exactly the same paired rare-redraw limit at ages 1,2,3."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import json
import sys

from rare_crossing import gap, isolate
from stability import counts, compare


def points():
    n = 14
    table = list(counts(n))
    for i in range(51):
        c = F(i, 200)
        weights = [c**k/factorial(k) for k in range(n+1)]
        s = sum(weights)
        tail = weights[n]*c/(n+1)/(1-c/(n+2))
        amount = tail+13*c*weights[n]/(1-c/(n+1))
        assert amount < F(1, 10**16)
        row = [sum(w*u/32**(k+1) for k, (w, u) in enumerate(zip(weights, col)))/s
               for col in zip(*table)]
        a, b = gap(c)
        assert sum(row[:3]) == 1 and row[0] > row[2]
        assert abs((row[4]-row[3])-a/32) <= 3*amount+b-a
        yield row[0], row[2], row[3], row[4]


def drawing():
    bg, ink, muted = "#fafbf8", "#122f38", "#435d67"
    colors = ["#b44b1c", "#006c70"]
    grid, shade = "#cddbd9", "#e4f1ee"
    data = list(points())
    root = isolate()[0]
    summary = compare()
    probs = summary["probabilities"]
    margins = summary["conditional_margin"]
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1180 636" '
           'width="1180" height="636" role="img" aria-labelledby="title desc">',
           '<title id="title">How often each controller wins and how much it saves</title>',
           '<desc id="desc">With report ages one, two and three the held controller wins '
           'strictly more runs throughout. Above the crossover near 0.11517 expected redraws the local '
           'controller saves more packets on average. The curves are limiting values.</desc>',
           f'<rect width="1180" height="636" fill="{bg}"/>',
           '<g font-family="DejaVu Sans, sans-serif">']

    def text(x, y, msg, size=17, color=ink, weight=400, anchor="start"):
        out.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" fill="{color}" '
                   f'font-weight="{weight}" font-size="{size}">{msg}</text>')

    def line(x1, y1, x2, y2, color, width=1, dash="none"):
        out.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" '
                   f'stroke="{color}" stroke-dasharray="{dash}" stroke-width="{width}"/>')

    def box(x, y, w, h, fill):
        out.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{fill}"/>')

    text(40, 50, "The local sender wins less often, but its wins can be larger", 30, weight=700)
    text(41, 85, "Long runs   /   Three relays   /   Report ages of 1, 2 and 3 epochs", 18, muted)
    for i, (x, name) in enumerate([(778, "Held route"), (970, "Local queues")]):
        line(x, 79, x+33, 79, colors[i], 5, "none" if not i else "10,4")
        text(x+43, 85, name, 18, colors[i], 700)

    for panel, origin in enumerate((100, 675)):
        title = ("Share of runs won", "Packets saved per run")[panel]
        desc = ("Strict wins only. Most runs tie.", "A loss or tie contributes zero.")[panel]
        text(origin-60, 148, title, 24, weight=700)
        text(origin-60, 179, desc, 18, muted)
        high = F(4 if panel == 0 else 8, 25)
        center = origin+round(float(1840*root), 4)
        if panel:
            box(center, 211, origin+460-center, 232, shade)
            line(center, 211, center, 443, muted, 1.7, "5,5")
        for i in range(5):
            y = 443-58*i
            line(origin, y, origin+460, y, grid, 1.2)
            tick = f"{4*i}%" if not panel else f"{8*i/100:.2f}"
            text(origin-11, y+6, tick, 16, muted, anchor="end")
        for i in range(6):
            x = origin+92*i
            text(x, 472, "0" if not i else f"{i/20:.2f}", 16, muted, anchor="middle")
        for j, color in enumerate(colors):
            pts = " ".join(f"{origin+9.2*i:.2f},{443-float(row[2*panel+j]/high)*232:.3f}"
                           for i, row in enumerate(data))
            dash = "none" if not j else "10,5"
            out.append(f'<polyline points="{pts}" stroke="{color}" stroke-linecap="round" '
                       f'stroke-dasharray="{dash}" stroke-width="4.2" fill="none"/>')
        if panel:
            text(center-11, 410, "0.11517", 17, ink, 700, "end")
            text(center+22, 409, "Local saves more", 18, colors[1], 700)

    text(590, 512, "Expected redraws during traffic in the limit,  c = E(1 − p)", 19, muted, 400, "middle")
    box(40, 538, 1100, 75, "#e9efef")
    text(60, 569, "At c = 0.125", 19, ink, 700)
    text(60, 594, f"{float(probs['tie'][0])*100:.2f}% tie", 17, muted)
    for j, key in enumerate(("held_win", "queue_win")):
        rate = float(probs[key][0])*100
        saved = float(margins[key][0])
        x = 284+437*j
        text(x, 569, f"{('Held', 'Local')[j]} wins {rate:.2f}% of runs", 19, colors[j], 700)
        text(x, 594, f"Mean margin when it wins  ·  {saved:.3f} packets", 17, ink)
    return "\n".join(out+['</g>', '</svg>', ''])


if __name__ == "__main__":
    svg = drawing()
    dest = Path(__file__).resolve().parents[2]/"rare.svg"
    if sys.argv[1:] == ["--write"]:
        dest.write_text(svg)
    assert svg == dest.read_text()
    print(json.dumps(dict(status="pass", points_per_curve=51, series=4, file=dest.name)))

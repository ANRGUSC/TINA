"""Render only verified horizons. Both ends must round to the same labels."""
from pathlib import Path
from decimal import Decimal
import json
import sys

from horizon import BRACKETS

PATH = Path(__file__).resolve().parents[2] / "epochs.svg"


def drawing():
    bg, ink, muted = "#fafbf8", "#122f38", "#435d67"
    teal, ochre = "#086c71", "#c76933"
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1120 640" '
           'width="1120" height="640" role="img" aria-labelledby="title desc">',
           '<title id="title">Which controller loses fewer offers?</title>',
           '<desc id="desc">Each row shows the unique redraw threshold. '
           'Held routing wins below it. Queue routing wins above it. '
           'As the horizon increases from two to a hundred epochs, the threshold '
           'falls from 5.409 to 0.115 percent per boundary.</desc>',
           f'<rect width="1120" height="640" fill="{bg}"/>',
           '<g font-family="DejaVu Sans, sans-serif">']

    def text(x, y, label, size=17, color=ink, weight=400, anchor="start"):
        out.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" fill="{color}" '
                   f'font-weight="{weight}" font-size="{size}">{label}</text>')

    def rect(x, y, w, h, fill):
        out.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{fill}"/>')

    text(40, 50, "Which controller loses fewer offers?", 32, weight=700)
    text(40, 84, "Three relays  ·  report ages 1, 2 and 3 epochs  ·  three offers per epoch", 19, muted)
    rect(40, 111, 24, 18, ochre)
    text(75, 127, "Optimal held route", 18, weight=700)
    rect(322, 111, 24, 18, teal)
    text(357, 127, "Optimal queue-only routing", 18, weight=700)
    text(1075, 127, "White mark = equal expected loss", 16, muted, anchor="end")
    rect(40, 153, 1035, 1, "#bdccce")
    text(42, 185, "Epochs", 17, muted, 700)
    text(163, 185, "Redraw probability per boundary", 17, muted, 700)
    text(935, 185, "Crossover", 16, muted, 700, "end")
    text(1073, 185, "E × rate", 16, muted, 700, "end")
    for k in range(7):
        x = 163+100*k
        rect(x, 208, 1, 348, "#d4dddd")
        text(x, 579, f"{k}%", 16, muted, anchor="middle")
    for n, e in enumerate((2, 3, 5, 10, 20, 50, 100)):
        lo = BRACKETS[e]
        rates = [1-Decimal(lo+j)/10**9 for j in (0,1)]
        labels = [(f"{r*100:.3f}%", f"{e*r:.4f}") for r in rates]
        assert labels[0] == labels[1]
        pct, scaled = labels[0]
        y = 233 + n*50
        length = round(10000*sum(rates)/2, 3)
        text(105, y+6, e, 20, ink, 700, "end")
        rect(163, y-12, 600, 24, teal)
        rect(163, y-12, length, 24, ochre)
        rect(161+length, y-12, 4, 24, "#ffffff")
        text(935, y+6, pct, 20, ink, 700, "end")
        text(1073, y+6, scaled, 19, muted, anchor="end")
    text(40, 617, "A redraw resamples all exit states and can repeat the previous mask. The last column counts expected redraws.", 16, muted)
    return "\n".join(out+["</g>", "</svg>", ""])


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        PATH.write_text(drawing(), encoding="utf-8")
    assert PATH.read_text(encoding="utf-8") == drawing()
    print(json.dumps({"verified": PATH.name, "horizons": [2, 3, 5, 10, 20, 50, 100]}))

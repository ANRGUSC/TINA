"""Reproduce the two delay laws. Numerical plotting only. See the rational checks."""
from math import exp
import json
from pathlib import Path
import sys


def price(age):
    z = exp(-age)
    return min(4., 3+(3*(1-z)+age*z)/(2*(1+z)))


def drawing():
    ink, gray, rule = '#102f48', '#446075', '#cfdee5'
    blue, green, orange = '#245bbc', '#067c65', '#b54516'
    cross, joint, cap = .05756893624016854, .074491875081129205, 1.306558641
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1240 564" role="img" aria-labelledby="title desc">',
           '<title id="title">Two thresholds for delayed routing reports</title>',
           '<desc id="desc">Left, at a five-quarter delivery floor, the queue price crosses the rising held price at scaled age 0.05757. The held price crosses the queue price at held capacity at 0.07449. Right, for low floors the optimal held price reaches four at 1.30656. All exits are fair.</desc>',
           '<rect width="1240" height="564" rx="12" fill="#fbfdff"/>',
           '<g font-family="DejaVu Sans, sans-serif">']
    def label(x, y, text, size=16, color=gray, weight=400, align='start'):
        out.append(f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{color}" '
                   f'font-weight="{weight}" text-anchor="{align}">{text}</text>')
    def line(x1, y1, x2, y2, color=rule, width=1, dash='none'):
        out.append(f'<path d="M{x1:.2f} {y1:.2f}L{x2:.2f} {y2:.2f}" stroke="{color}" '
                   f'stroke-width="{width}" stroke-dasharray="{dash}"/>')
    def mark(x, y):
        out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="7" stroke="white" stroke-width="2.5" fill="{orange}"/>')
    def poly(points, col, thick=4, dash='none'):
        pairs = ' '.join(f'{x:.2f},{y:.2f}' for x, y in points)
        out.append(f'<polyline points="{pairs}" fill="none" stroke="{col}" stroke-width="{thick}" '
                   f'stroke-linejoin="round" stroke-dasharray="{dash}"/>')

    label(40, 42, 'Attempts per delivery', 25, ink, 700)
    label(1200, 41, 'Success probability ½   ·   Age in mean redraw intervals', 18, gray, 400, 'end')
    line(40, 63, 1200, 63)
    line(620, 85, 620, 501)
    for x0, title, subtitle in [
        (40, 'When queue feedback wins', 'Two sources, three relays  ·  Floor 1.25  ·  Three slots'),
        (650, 'When reports stop saving attempts', 'Any matching graph  ·  Floor below ¼ of matching size')]:
        label(x0, 104, title, 22, ink, 700)
        label(x0, 133, subtitle, 17)
    def panel(left, end, height, ticks, ages):
        x = lambda a: left+480*a/end
        y = lambda p: 432-(p-3)*246/height
        for v in ticks:
            line(left, y(v), left+480, y(v))
            label(left-12, y(v)+5, f'{v:.2f}', align='end')
        for a in ages:
            u = x(a)
            line(u, 432, u, 439, gray)
            label(u, 461, f'{a:g}', align='middle')
        return x, y
    x, y = panel(105, .125, .125, [3, 3.03, 3.06, 3.09, 3.12],
                 [0, .025, .05, .075, .1, .125])
    line(x(cross), y(107/35), x(cross), 432, orange, 2, '4 4')
    line(x(joint), y(price(joint)), x(joint), 432, orange, 2, '4 4')
    def price_at_capacity(a):
        z = exp(-a)
        return 3+6*z/(7*(8+3*z))
    poly([(x(a/800), y(price_at_capacity(a/800))) for a in range(101)], green, 2.5, '6 4')
    line(105, y(107/35), 585, y(107/35), green, 4)
    poly([(x(a/800), y(price(a/800))) for a in range(101)], blue)
    label(117, y(107/35)+29, 'Queue at floor', 16, green, 700)
    label(117, y(3.078)-12, 'Queue at held capacity', 16, green, 700)
    mark(x(joint), y(price(joint)))
    label(x(joint)+66, y(price(joint))-10, '0.07449', 16, orange, 700)
    label(501, 206, 'Held', 17, blue, 700, 'end')
    mark(x(cross), y(107/35))
    label(x(cross)-14, y(107/35)-10, '0.05757', 16, orange, 700, 'end')
    label(345, 498, 'Scaled report age', 17, ink, 700, 'middle')
    x, y = panel(715, 2., 1., [3, 3.25, 3.5, 3.75, 4], [0, .5, 1, 1.5, 2])
    line(x(cap), y(4), x(cap), 333, orange, 2, '4 4')
    line(x(cap), 370, x(cap), 432, orange, 2, '4 4')
    poly([(x(a/100), y(3+(1-exp(-a/100))/(1+exp(-a/100)))) for a in range(201)], gray, 2.5, '6 5')
    poly([(x(a/100), y(price(a/100))) for a in range(201)], blue)
    mark(x(cap), y(4))
    label(x(cap)+14, 215, '1.30656', 18, orange, 700)
    label(837, 268, 'Held', 17, blue, 700, 'end')
    label(1174, 357, 'Earlier lower bound', 16, gray, 600, 'end')
    label(955, 498, 'Scaled report age', 17, ink, 700, 'middle')
    label(620, 542, 'Each panel uses a different delivery guarantee. Both count rejected first hops and automatic retries.',
          16, gray, 400, 'middle')
    return '\n'.join(out+['</g>', '</svg>', ''])


if __name__ == '__main__':
    path = Path(__file__).resolve().parents[2]/'spare.svg'
    assert price(.05756893) < 107/35 < price(.05756894)
    assert price(.07449187) < 3.073772745 < price(.07449188)
    assert price(1.30655864) < 4 == price(1.30655865)
    svg = drawing()
    if sys.argv[1:] == ['--write']:
        path.write_text(svg)
    assert path.read_text() == svg
    print(json.dumps(dict(status='pass', file=path.name, panels=2)))

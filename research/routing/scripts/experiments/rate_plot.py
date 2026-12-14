"""Draw the efficiency crossing and the mixed-age matching example."""
from math import exp, log
from pathlib import Path
import json
import sys

from price_cross import q, beta, r1, a, bmax, hmax, TAU, modes, critical


def gap(c, rho):
    # Only for plotting. See price_cross.py for certified enclosures.
    h = float(hmax) - sum(float(v)*(1-exp(-float(t)*c))/(float(t)*c)
                           for v, t in modes)
    u = max(c*(rho-.5)/(float(q)-.5), min(c*rho/float(q), float(TAU[0])))
    k = (float(bmax)-1)*u-float(beta)+(float(beta)+float(r1/a)*u)*exp(-float(a)*u)
    return h - (1+float(q)*k/(rho*c))


def root(rho):
    lo, hi = 4., 1e5
    for _ in range(65):
        mid = (lo+hi)/2
        if gap(mid, rho) < 0:
            lo = mid
        else:
            hi = mid
    return lo


def drawing():
    ink, gray, rule = '#142e41', '#415969', '#cedbdd'
    blue, teal, rust = '#20529a', '#007360', '#a34322'
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1220 570" role="img">',
           '<title>Delivery requirements and delayed link reports</title>',
           '<desc>Three-relay price equality diverges at a 54.994 percent floor. '
           'Two sources on three fair relays retain full capacity with two fresh reports.</desc>',
           '<rect width="1220" height="570" fill="#fcfdfb"/>',
           '<g font-family="DejaVu Sans, sans-serif">']
    def label(x, y, t, size=16, color=gray, weight=400, anchor='start'):
        out.append(f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{color}" '
                   f'font-weight="{weight}" text-anchor="{anchor}">{t}</text>')
    def line(x, y, u, v, col=rule, w=1, dash='none'):
        out.append(f'<path d="M{x:.2f},{y:.2f} L{u:.2f},{v:.2f}" stroke="{col}" '
                   f'stroke-width="{w}" stroke-dasharray="{dash}"/>')
    def curve(pts, col, fill='none', w=4):
        points = ' '.join(f'{x:.2f},{y:.2f}' for x, y in pts)
        out.append(f'<polyline points="{points}" fill="{fill}" stroke="{col}" '
                   f'stroke-width="{w}" stroke-linejoin="round"/>')
    def mark(x, y):
        out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="6" fill="{ink}" stroke="#fff" stroke-width="2"/>')

    line(609, 36, 609, 535)
    label(40, 44, 'Which sender spends fewer attempts?', 24, ink, 700)
    label(40, 74, 'One source  /  three relays  /  no idle command', 17)
    label(646, 44, 'How much throughput survives delay?', 24, ink, 700)
    label(646, 74, 'Two sources  /  three fair relays  /  idle allowed', 17)
    label(40, 116, 'Required fraction delivered', 16, ink, 700)
    label(646, 116, 'Maximum deliveries per slot with held matchings', 16, ink, 700)

    x = lambda c: 94+469*log(c/5)/log(1000)
    y = lambda r: 434-293*r/.8
    pts = [(x(c), y(i/2000)) for i in range(1, 1100)
           if (c := root(i/2000)) < 5000]
    lo, hi = .5, float(critical)
    for _ in range(60):
        mid = (lo+hi)/2
        if gap(5000., mid) < 0:
            hi = mid
        else:
            lo = mid
    pts += [(563, y(lo))]
    curve([(94, 434), (94, 141), (563, 141), (563, 434), (94, 434)], 'none', '#e6effc')
    curve([(pts[0][0], 434)]+pts+[(563, 434)], 'none', '#d8f2e9')
    for k in (0, 20, 40, 60, 80):
        v = y(k/100)
        line(94, v, 563, v)
        label(82, v+6, str(k)+'%', anchor='end')
    for k in (5, 10, 30, 100, 300, 1000, 5000):
        u = x(k)
        label(u, 460, f'{k:,}', anchor='middle')
        line(u, 434, u, 440, gray)
    line(94, y(float(critical)), 563, y(float(critical)), rust, 1.7, '6 5')
    curve(pts, ink)
    label(112, 174, 'Held is cheaper', 20, blue, 700)
    label(553, 205, '54.994% limit', 16, rust, 700, 'end')
    label(530, 352, 'Queue is cheaper', 20, teal, 700, 'end')
    u, v = x(root(.5)), y(.5)
    mark(u, v)
    line(u+4, v+6, u+17, v+26, ink, 1.6)
    label(u+24, v+34, '50% at c ≈ 65', 17, ink, 700)
    label(328, 496, 'Redraw scale  c = Er   (log scale)', 17, ink, 700, 'middle')
    label(328, 532, 'Above the dashed line, held wins for all finite c.', 16, gray, 400, 'middle')

    x = lambda u: 720+450*u/4
    y = lambda v: 434-293*(v-1)/.4
    for k in range(5):
        v = y(1+k/10)
        line(720, v, 1170, v)
        label(707, v+6, f'{1+k/10:.1f}', anchor='end')
        label(x(k), 460, k, anchor='middle')
        line(x(k), 434, x(k), 440, gray)
    for i, (start, move, color) in enumerate(((1.375, 0, teal), (1.25, .125, blue), (1., .375, rust))):
        curve([(x(t/40), y(start+move*exp(-t/40))) for t in range(161)], color)
    label(1155, y(1.375)+26, 'One slow report', 17, teal, 700, 'end')
    label(1155, y(1.25)+30, 'Two slow reports', 17, blue, 700, 'end')
    label(1155, y(1.046), 'All three slow', 17, rust, 700, 'end')
    label(945, 496, 'Scaled age of each slow report  ar', 17, ink, 700, 'middle')
    label(945, 532, 'Fast reports are one epoch old. Each exit works half the time.', 15, gray, 400, 'middle')
    return '\n'.join(out+['</g>', '</svg>', ''])


if __name__ == '__main__':
    assert 64.99554532 < root(.5) < 64.99554533
    assert 191.82640352 < root(.54) < 191.82640353
    path = Path(__file__).resolve().parents[2]/'rate.svg'
    svg = drawing()
    if sys.argv[1:] == ['--write']:
        path.write_text(svg)
    assert path.read_text() == svg
    print(json.dumps(dict(status='pass', file=path.name, panels=2)))

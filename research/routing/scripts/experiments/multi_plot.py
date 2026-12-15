"""Compare the four-relay price crossing and the effect of holding time."""
from fractions import Fraction
from math import exp
from pathlib import Path
import json
import sys

from multi_cross import crossings, survival
from multi_four import line, RANGES


def prices(b, a):
    z = exp(-a)
    rate = 1 + 5*z/8
    held = min(4., 3+(3*(1-z)+a*z)/(2*(1+z)))
    letters = next(s for low, high, s in RANGES if low <= b and (high is None or b <= high))
    _, _, failures = line(letters, 1/b, rate)
    return 2+failures/rate, held


def intersection(b):
    lo, hi = 0., .25
    for _ in range(52):
        mid = (lo+hi)/2
        queue, held = prices(b, mid)
        if queue > held:
            lo = mid
        else:
            hi = mid
    return (hi+lo)/2


def witness():
    """Check both strict margins at one quarter of a mean interval."""
    age = Fraction(1, 4)
    z = survival(age)[1]
    y = Fraction(13, 8)
    _, _, f = line('ABCGIJ', Fraction(1, 10), y)
    price = 2+f/y
    assert price == Fraction(3743, 1183) < Fraction(3164, 1000)
    assert 1+Fraction(5, 8)*z < Fraction(1487, 1000) < y
    assert min(4, 3+(3*(1-z)+age*z)/(2*(1+z))) > Fraction(3241, 1000)
    assert 1+Fraction(5, 8)*survival(age)[0] > Fraction(5, 4)
    return dict(rate=str(y), price=str(price), held_rate_below='1.487',
                held_price_above='3.241', age=str(age))


def drawing():
    ages = {b: intersection(b) for b in range(2, 41)}
    for b, data in crossings(Fraction(11, 16)).items():
        lo, hi = data['bracket']
        assert lo < ages[b] < hi and data['eligible_floor'] > Fraction(5, 4)
    assert all(ages[b+1] <= ages[b]+1e-12 for b in range(2, 40))
    ink, muted, rule = '#122e42', '#445c6e', '#d5e0e7'
    green, orange, blue = '#05725d', '#b44913', '#2555b1'
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1230 538" role="img" aria-labelledby="title desc">',
           '<title id="title">When queue feedback can win on both measures</title>',
           '<desc id="desc">Two sources and four fair relays. At ten slots the queue price at held capacity crosses the held price at 10.44 percent of a mean redraw interval. Longer commitments lower the crossing age.</desc>',
           '<rect width="1230" height="538" rx="14" fill="#fbfdff"/>',
           '<g font-family="DejaVu Sans, sans-serif">']

    def text(x, y, value, size=15, color=muted, bold=False, anchor='start'):
        out.append(f'<text x="{x:.2f}" y="{y:.2f}" text-anchor="{anchor}" font-size="{size}" '
                   f'font-weight="{700 if bold else 400}" fill="{color}">{value}</text>')

    def path(points, color=rule, w=1, dash='none'):
        coords = ' '.join(f'{x:.2f},{y:.2f}' for x, y in points)
        out.append(f'<polyline points="{coords}" fill="none" stroke="{color}" '
                   f'stroke-width="{w}" stroke-dasharray="{dash}" stroke-linejoin="round"/>')

    def dot(x, y, r, c):
        out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{c}" stroke="white" stroke-width="1.3"/>')

    text(36, 44, 'When can queues beat both held benchmarks?', 27, ink, True)
    text(36, 76, 'Two sources  /  Four fair relays  /  At least 1.25 deliveries per slot  /  Shared interference changes', 17)
    path([(36, 98), (1194, 98)])
    text(36, 136, 'Price with ten slots per epoch', 20, ink, True)
    text(36, 163, 'Attempts per delivery', 16)
    text(647, 136, 'Crossing age by epoch length', 20, ink, True)
    text(647, 163, 'Crossing age as a share of one mean redraw interval', 16)
    x1, y1 = lambda a: 102+463*a/.25, lambda p: 427-240*(p-3)/.25
    x2, y2 = lambda b: 712+460*(b-2)/38, lambda a: 427-240*a/.16
    for j in range(6):
        for left, right, y, label in [(102, 565, y1(3+j*.05), f'{3+j*.05:.2f}'),
                                      (712, 1172, y2(j*.03), f'{3*j}%')]:
            path([(left, y), (right, y)])
            text(left-11, y+5, label, anchor='end')
        text(x1(j/20), 452, f'{5*j}%', anchor='middle')
    for b in (2, 5, 10, 15, 20, 25, 30, 35, 40):
        text(x2(b), 452, b, anchor='middle')
    for i, c in enumerate((green, orange)):
        path([(x1(j/1000), y1(prices(10, j/1000)[i])) for j in range(251)], c, 3.6)
    x, y = x1(ages[10]), y1(prices(10, ages[10])[0])
    path([(x, y), (x, 427)], ink, 1.4, '4 5')
    dot(x, y, 6, ink)
    text(113, 236, 'Queue price at held capacity', 15, green, True)
    text(111, 340, 'Held minimum', 15, orange, True)
    text(x+12, y+33, '10.44%', 17, ink, True)
    path([(x2(b), y2(a)) for b, a in ages.items()], blue, 2)
    for b, a in ages.items():
        dot(x2(b), y2(a), 5.8 if b in (3, 10, 18) else 3.7, blue)
    for b in [3, 10, 18]:
        text(x2(b)+13, y2(ages[b])-10, f'{b} slots   {ages[b]:.2%}', 15, blue, True)
    text(333, 483, 'Report age / mean redraw interval', 16, ink, True, 'middle')
    text(942, 483, 'Slots per epoch', 16, ink, True, 'middle')
    text(36, 517, 'Prices are limiting ratios of expected counts. Each dot uses an integer epoch length with the same redraw law per epoch.', 15)
    return '\n'.join(out+['</g>', '</svg>', ''])


if __name__ == '__main__':
    svg = drawing()
    target = Path(__file__).resolve().parents[2]/'multi.svg'
    if sys.argv[1:] == ['--write']:
        target.write_text(svg)
    assert target.read_text() == svg
    print(json.dumps(dict(status='pass', file=target.name, panels=2, ages=39, witness=witness())))

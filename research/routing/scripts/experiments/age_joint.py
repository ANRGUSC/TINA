"""Check the joint age certificate and render the asymptotic price curves."""
import argparse
from fractions import Fraction as F
import json
from math import comb, log, exp
from pathlib import Path


def finite():
    d, b, E, A, m, k = 1280, 2, 262144, 448, 22, 5
    u, v, r, rho = F(15, 16), F(1, 2), F(1, 512), F(3, 4)
    z = (1-r)**A
    p, a = u*v, u*(1-v)
    L = z + (1-z)*p
    U = L + (1-z)*a/b
    B = 1+(E-1)*r
    D = (m+b)//b
    assert D == 12 and r*A == F(7, 8)
    rare = sum(comb(m,j)*a**j*(1-a)**(m-j) for j in range(k))
    Q = u*(1-(1-v)**k-2*rare-(D-1)*r-F(1, E*r)-D*B/E)
    # The extra cost of the queue observation is m units per slot.
    queue_price = (m+k+2+F(k+1,b*E))/Q
    terminal = d*(1-v)/(b*E)
    charge = b*(1-r*v)/(r*v)
    price = 2 + charge*(1-(L+terminal)/rho)
    mean, var = d*p, d*p*(1-p)
    cheb = U*(1-var/(mean-A+1)**2)
    # Independently sum the left tail with a common integer denominator.
    tail = F(sum(comb(d,j)*15**j*17**(d-j) for j in range(A)), 32**d)
    assert charge == 2046 and F(69125, 100000) > L+terminal
    assert cheb > F(815,1000) > rho and U*(1-tail) >= cheb
    assert U < F(827,1000) < F(854,1000) < Q
    assert price > 162 and queue_price < 34
    # Report outward roundings without discarding precision during tests.
    floor = lambda x: x.numerator*10**8//x.denominator
    return dict(rate_bounds_1e8=dict(held_witness=floor(cheb),
                                     exact_tail_witness=floor(U*(1-tail)),
                                     held_upper=-floor(-U), queue_lower=floor(Q)),
                price_bounds_1e8=dict(held_lower=floor(price),
                                      queue_upper=-floor(-queue_price)))


def chart():
    """Two limits for fair links with two slots per held epoch."""
    ink, muted, grey = '#142f46', '#476277', '#dce5ea'
    blue, green, amber = '#2264ad', '#006d60', '#ae4617'
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1100 432" '
           'width="1100" height="432" role="img">',
           '<title>Delivery crossovers and the transmission cost above baseline</title>',
           '<desc>For fair two-link paths the queue rate is one half. Held rates cross it '
           'at log 3 and log 5. At age log 4, the scaled price starts rising at 7/16.</desc>',
           '<rect width="1100" height="432" fill="#fbfcfd"/>',
           '<g font-family="DejaVu Sans, sans-serif">']

    def label(x,y,t,c=ink,size=15,w=400,anchor='start'):
        out.append(f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{c}" '
                   f'font-weight="{w}" text-anchor="{anchor}">{t}</text>')

    def line(x,y,x2,y2,c=grey,l=1,dash='none'):
        out.append(f'<line x1="{x:.2f}" y1="{y:.2f}" x2="{x2:.2f}" y2="{y2:.2f}" '
                   f'stroke="{c}" stroke-width="{l}" stroke-dasharray="{dash}"/>')

    def dot(x,y,c):
        out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" fill="{c}" r="5" '
                   f'stroke="#fbfcfd" stroke-width="2"/>')

    def curve(p,c):
        coords = ' '.join(f'{x:.2f},{y:.2f}' for x,y in p)
        out.append(f'<polyline points="{coords}" fill="none" stroke="{c}" '
                   'stroke-linejoin="round" stroke-width="3.5"/>')

    label(30,36,'When queues overtake held routing',size=21,w=700)
    label(30,64,'Deliveries per slot  ·  fair links, two-slot commitments',muted,15)
    label(596,36,'The price of extra deliveries',size=21,w=700)
    label(596,64,'Held attempts per delivery × r  ·  age log 4, dr → ∞',muted,15)
    line(566,25,566,404)
    x = lambda s: 80+145*s
    y = lambda s: 365-270*(s-.2)/.8
    for v in (.25,.5,.75,1):
        line(80,y(v),515,y(v))
        label(68,y(v)+5,f'{v:.2f}',muted,14,400,'end')
    for t in (0,1,2,3):
        label(x(t),384,str(t),muted,14,400,'middle')
    line(80,365,515,365)
    for w,c in ((.25,blue),(.375,amber)):
        curve([(x(i/100),y(w+(1-w)*exp(-i/100))) for i in range(301)],c)
    line(80,y(.5),515,y(.5),green,2.3,'6 4')
    label(513,y(.5)-10,'Queues',green,15,700,'end')
    for t,c,txt,offset,anchor in [(log(3),blue,'log 3',-10,'end'),(log(5),amber,'log 5',10,'start')]:
        line(x(t),y(.5),x(t),365,c,1.2,'3 4')
        dot(x(t),y(.5),c)
        label(x(t)+offset,y(.5)+(26 if t < 1.5 else -13),txt,c,15,700,anchor)
    for i,c,t in [(0,amber,'Held, dr → ∞'),(1,blue,'Held, dr → 0')]:
        line(330,111+27*i,355,111+27*i,c,3)
        label(365,116+27*i,t,c,15,600)
    label(296,414,'Report age in mean redraw intervals',ink,15,500,'middle')

    x = lambda s: 644+410*(s-.375)/(.53125-.375)
    y = lambda s: 365-270*s/.8
    for v in (0,.2,.4,.6,.8):
        line(644,y(v),1054,y(v))
        label(632,y(v)+5,f'{v:.1f}',muted,14,400,'end')
    for t,txt in [(.375,'3/8'),(.4375,'7/16'),(.5,'1/2'),(.53125,'17/32')]:
        label(x(t),386,txt,muted,14,400,'middle')
    line(x(.5),365,x(.5),y(.5),muted,1.3,'3 4')
    line(x(.4375),345,x(.4375),365,blue,1.3,'3 4')
    curve([(x(t),y(4*(1-.4375/t))) for t in [.4375+i/3200 for i in range(301)]],amber)
    line(x(.375),365,x(.4375),365,blue,3.5)
    dot(x(.5),y(.5),amber)
    dot(x(.4375),365,blue)
    label(650,140,'At 1/2 delivery per slot',ink,16,700)
    label(650,164,'price grows as 1/(2r)',amber,16,700)
    line(834,173,x(.5)-7,y(.5)-2,amber,1.2)
    label(650,332,'Bounded price',blue,15,700)
    label(849,414,'Required deliveries per slot',ink,15,500,'middle')
    return '\n'.join(out+['</g>','</svg>',''])


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--write', action='store_true', help='regenerate the figure')
    args = ap.parse_args()
    result = finite()
    svg = Path(__file__).resolve().parents[2] / 'age.svg'
    if args.write:
        svg.write_text(chart(), encoding='utf-8')
    assert svg.read_text(encoding='utf-8') == chart()
    print(json.dumps(result, indent=2, sort_keys=True))

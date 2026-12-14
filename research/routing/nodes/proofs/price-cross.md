---
id: "proof-price-cross"
title: "A single price crossing below a critical delivery fraction"
state: "S7"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-queue-rate", "proof-held-rate", "proof-pooled-floor"]
enables: ["causeway-rate"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/price_cross.py", "command": "python scripts/experiments/price_cross.py", "last_exit_code": 0}]}
extension_hooks: []
---

# A single price crossing below a critical delivery fraction

**At a delivery floor of one half, the held sender stays cheaper
until $c$ reaches about $64.996$. At three quarters and nine tenths
it stays cheaper for every finite $c$.** Here $c=Er$ is the horizon
in epochs times the redraw probability. Compare the [held](held-rate.md)
and [queue-only](queue-rate.md) minimum pooled attempts per delivery
as $E\to\infty$, $r\to0$, with strictly positive report ages of
maximum $a$ satisfying $ar\to0$. The floor requires at least $\rho$
deliveries per offer in expectation, including recovery.

Put $q=31/32$. For every fixed $0<\rho<q$ the limiting prices have
the following comparison, with
$$
 \rho_0=\frac{3107936}{5651407}=0.5499402184\ldots .
$$

* For $\rho<\rho_0$ there is exactly one crossing $c_*(\rho)>0$.
  Held is cheaper below it and queue-only is cheaper above it.
  The crossing increases strictly and continuously with the floor.
* For $\rho\ge\rho_0$ held is cheaper for every finite $c$.
  At $c\to\infty$ the limiting prices tie only at $\rho_0$.

| Floor $\rho$ | Certified interval for $c_*(\rho)$ | Queue schedule at equality |
|---:|---:|---|
| $1/16$ | $(8.57205568,8.57205569)$ | Wait, then search |
| $1/8$ | $(21.95089359,21.95089360)$ | Wait, use A, then search |
| $1/2$ | $(64.99554532,64.99554533)$ | Wait, use A, then search |
| $17/32$ | $(99.90505874,99.90505875)$ | Use A, then search |
| $27/50$ | $(191.82640352,191.82640353)$ | Use A, then search |
| $549/1000$ | $(2103.84324,2103.84325)$ | Use A, then search |

## Comparing the two averages

Subtract two from both prices and denote the results by $H(c)$ and
$Q(c,\rho)$, respectively. At zero they are $2/31$ and $23/31$.
The held formula gives $cH(c)=\int_0^c h(t)\,dt$ with
$$
 h(t)=H_\infty-\frac{1}{93}\left(
 \frac{1425}{16}e^{-t/2}-\frac{20}{13}e^{-13t/16}
              +\frac{55}{32}e^{-t}\right),
 \qquad H_\infty=\frac{13207}{12896}.
$$
This $h$ increases strictly since the positive term
$(1425/32)e^{-t/2}$ in $93h'$ dominates $(5/4)e^{-13t/16}$.

Expanding the queue formula gives
$$
 b(t)=b_\infty-\left(\frac{1450}{3751}+\frac{75}{5456}t\right)
                  e^{-11t/16},\qquad b_\infty=\frac{4233}{3751}.
$$
Let $I(u)=\int_0^u b(t)\,dt$ and $b(\tau)=1$. The scaled duration
of search $u$ is $\tau$ clipped to the interval
$$
 c\,\max\left(0,\frac{\rho-1/2}{q-1/2}\right)\ \le u\le\ c\rho/q.
$$
For $c>0$ all three queue schedules give the same expression in
their respective durations,
$$
 Q=1+\frac q{c\rho}(I(u)-u).
$$
If $u=c\rho/q$ this is the average $I(u)/u$. The expression is
differentiable across the two changes of schedule since $b(\tau)=1$.

In particular $Q\ge23/31$. As $c\to\infty$ the limit is
$$
 Q_\infty(\rho)=
 \begin{cases}
 1,&\rho\le1/2,\\
 1+d(2-1/\rho),&\rho>1/2,
 \end{cases}
 \qquad d=\frac{q(b_\infty-1)}{2q-1}=\frac{241}{1815}.
$$
Equating the second line to $H_\infty$ yields
$\rho_0=d/(2d+1-H_\infty)$.

## Every zero is simple and points in the same direction

We use the following strict estimates. Rational checks are described
below.
$$
 \begin{gathered}
 H(5)<7/10<23/31,\qquad H(8)<4/5<I(1),\\
 b(1)<94/100<h(5),\qquad h(8)>1,\qquad
 5(h(5)-H(5))>6/5.
 \end{gathered}
$$
Since $H$ increases, $H-Q<0$ through $c=5$.

**Floors at least one half.** Differentiating gives
$$
 c^2 H'(c)=\int_0^c t h'(t)\,dt,\qquad
 c^2\partial_c Q=\frac q\rho\bigl(u b(u)-I(u)\bigr).
$$
The second formula holds also in the middle schedule where $u$
is constant, by $b(u)=1$. The held expression increases, and at
five it equals $5(h(5)-H(5))$. The queue expression is bounded by
$$
 \frac q\rho\int_0^\infty(b_\infty-b(t))\,dt
 \le 2q\beta<6/5,\qquad \beta=24400/41261 .
$$
Hence $H-Q$ increases strictly from $c=5$ onward. Its limit decides
whether there is a crossing, including when the limit is zero.

**Smaller floors.** Now $u=\min(c\rho/q,\tau)$ and
$$
 \frac{d}{dc}\bigl(c(H-Q)\bigr)=h(c)-b(u).
$$
This is positive for $c\ge8$. For $5<c<8$ a zero requires
$c\rho/q<1$. Indeed for $c\rho/q\ge1$, $Q\ge I(1)$ by the increasing
average up to $\tau>1$ and the positive derivative thereafter.
This exceeds $H(8)$. Thus at any zero in this interval
$h(c)\ge h(5)>b(1)>b(u)$. Every zero crosses strictly upward,
and continuity rules out two such zeros without an intervening
zero of a different kind. Existence follows from $H_\infty>1$.

The distinction between one crossing and a monotone price difference
matters at small floors. At $\rho=1/16$ the limit of
$c^2\partial_c(H-Q)$ is $\alpha-16q(\tau-I(\tau))<0$, where
$$
 \alpha=\int_0^\infty(H_\infty-h(t))\,dt=\frac{320785}{167648}.
$$
The difference decreases eventually while remaining positive.

## Moving the floor

For each $c>0$ the queue price increases strictly with $\rho$.
In the first schedule it is an increasing average. In the middle
schedule $I(\tau)-\tau<0$. In the last schedule
$\rho\partial_\rho u\ge u$ and $b(u)\ge1$, so the derivative of
$Q$ is at least $q(u b(u)-I(u))/(c\rho^2)>0$. Since the held price
is independent of the floor, the unique crossing increases strictly.
Continuity follows by bracketing each crossing by two strict signs
and varying the floor slightly.

As $\rho\downarrow0$ the crossing tends to the solution of
$H(c)=23/31$ in $(6.52071341,6.52071342)$. This is a limit of
positive fixed floors. The [one-packet optimum](floor.md) at zero
floor uses a different order of limits.

As $\rho\uparrow\rho_0$ the crossing tends to infinity, since a
bounded subsequence would give a finite equality at $\rho_0$.
The last schedule then applies with $u\to\infty$. At equality,
$$
 c_*\left(H_\infty-Q_\infty(\rho)\right)
 =\alpha-\frac q\rho\beta+o(1).
$$
Indeed the two integrated deficits tend to $\alpha$ and $\beta$.
Since $H_\infty-Q_\infty(\rho)=d(1/\rho-1/\rho_0)$,
$$
 \lim_{\rho\uparrow\rho_0}(\rho_0-\rho)c_*(\rho)
 =\frac{\rho_0^2}{d}\left(\alpha-\frac q{\rho_0}\beta\right)
 =\frac{697558825810800}{351322411876139}=1.985523\ldots .
$$

## What this implies at finite horizons

Strict signs transfer along the stated scaling whenever the limiting
gap is nonzero. At $\rho=\rho_0$ and $c\to\infty$ the held advantage
is $(\alpha-q\beta/\rho_0+o(1))/c$ in the limiting curves. Thus it
also holds for the finite optima if $aEr^2\to0$, by the two error
estimates.

For a fixed $0<\rho<\rho_0$ and $a=o(E)$, every sufficiently large
horizon has a finite equality near $c_*(\rho)$. On a compact interval
around that point the two optima are continuous in $c$ for large $E$.
There are finitely many deterministic programs and their expected
counts are continuous. The simplex of initial mixtures is compact,
and the floor keeps the ratio denominator positive. Each class
has a strictly feasible policy by full search or the complete-report
rule. Thus a feasible optimizer at a point can be approximated by
strictly feasible mixtures, which remain feasible nearby. This
gives continuity together with compactness, so the two strict signs
on the interval give an equality inside.

Conversely any sequence of finite equalities with $r\to0$, $ar\to0$
at this floor has
$$
 Er=c_*(\rho)+O_\rho((a+1)/E).
$$
Divergence and other finite limit points are excluded by their
strict limiting signs. Near the crossing, use the nonzero derivative
and the uniform price errors. This does not establish uniqueness
for the finite experiments.

## Verification

[price_cross.py](../../scripts/experiments/price_cross.py) checks
the coefficients from the two price formulas, the integral constants,
all strict estimates and both signs at every displayed crossing
bracket. It bounds $\tau$ between $1.686727778401888$ and
$1.686727778401889$. For $e^{-x}$ it halves the argument until at
most one, bounds the exponential by Taylor sums of degrees 22 and
23 and raises both rational endpoints to the matching power of two.
For $x\ge64$ it uses $[0,2^{-64}]$. No floating point sign is used.

## Connected nodes

- Uses [The optimal queue sender has three operating regimes](queue-rate.md)
- Uses [The least pooled cost of a held route at a delivery floor](held-rate.md)
- Uses [Five halves is sharp only with at most one delivery](floor.md)
- Enables [The price of a delivery guarantee](../../causeways/rate.md)
- [Research index](../../INDEX.md)

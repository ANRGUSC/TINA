---
id: "proof-rare-local"
title: "Exact queue loss and its limit under rare redraws"
state: "S4"
track: "direct"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-rare", "proof-queue-epochs"]
enables: ["proof-rare-special", "hybrid-bracket", "proof-stability", "causeway-rare", "oracle-rare-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RareLocal.lean", "theorems": ["Routing.RareLocal.offset_advance", "Routing.RareLocal.offset_scaled", "Routing.RareLocal.offset_next", "Routing.RareLocal.reduced", "Routing.RareLocal.loss_next", "Routing.RareLocal.U_next", "Routing.RareLocal.W_next", "Routing.RareLocal.Z_next", "Routing.RareLocal.H_next", "Routing.RareLocal.initial", "Routing.RareLocal.triangular", "Routing.RareLocal.transformed", "Routing.RareLocal.closed_form"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/rare_local.py", "command": "python scripts/experiments/rare_local.py", "last_exit_code": 0}]}
extension_hooks: ["H53"]
---

# Exact queue loss and its limit under rare redraws

Start with A installed and three empty unit queues. Each mask lasts
three slots. At the next boundary it is copied with probability $p=1-r$
or sampled independently with probability $r$. The first mask and
all fresh masks have weights $(1,5,5,5,5,5,5,1)/32$ in bit order.
Let $C_E$ be the expected drops under [recency](queue-epochs.md),
including one lost offer per switch. Write
$$
 L_E(r)=32C_E-3E .
$$
This subtracts the expected cost of three losses per all-dead epoch
and expresses the result in units of $1/32$ of a drop. Recency attains
the queue-only optimum $Q_E$ for all $E$ if
$1-r\ge(131-16\sqrt{67})/3$, in particular throughout the range of
the crossing.

## Exact formula and limiting cost

Put $\alpha=11/16$ and define
$$
 B(r)=\frac{58528+663r}{3872},\qquad
 D(r)=\frac{5(14240+3833r)}{42592},\qquad
 F(r)=\frac{75(64+13r)}{61952}.
$$
For $E\ge2$, let $n=E-2$, $q=1-\alpha r$, $T=q^n$ and
$V=nr q^{n-1}$, with $V=0$ at $n=0$. Then for all $0\le r\le1$,
$$
 \boxed{L_E(r)=17+15r+nr B(r)+D(r)(1-T)-F(r)V.}
$$
The one-epoch value is $L_1=13$. In particular $L_E(0)=17$ for
$E\ge2$, and $L_2(r)=17+15r$.

At $r=c/E$ the optimal centered queue loss $Q(c)$ in drops satisfies
$$
 \boxed{\begin{aligned}
 L(c)&=\lim_{E\to\infty}L_E(c/E)=32Q(c)\\
 &=17+\frac{1829}{121}c+
 \frac{2225}{1331}(1-e^{-11c/16})-\frac{75}{968}c e^{-11c/16}.
 \end{aligned}}
$$
Convergence is uniform on compact intervals of $c\ge0$. On the
interval needed for the crossing, $0\le c\le1/4$, the finite loss is
already optimal for every $E\ge2$ and
$$
 \boxed{0\le L_E(c/E)-L(c)+\frac{139}{8}\frac cE
 \le\frac52\frac{c^2}{E}.}
$$
The sign matters when using a finite-horizon value to estimate the
limit. For $c>0$ in this interval the finite centered cost is lower.

## Why redraws have different marginal costs

The test history can survive arbitrarily many copies. If a working
route stays installed, a blocked packet on a different route can remain
in its queue until another redraw. That packet affects both setup and
the information obtained at the next service.

Write $B_0=B(0)$, $D_0=D(0)$ and $F_0=F(0)$. Differentiation gives
$$
 L'(c)=B_0+e^{-\alpha c}(\alpha D_0-F_0+\alpha F_0 c).
$$
Since $\alpha D_0>2F_0>0$, the slope decreases strictly from $259/16$
to $1829/121$. A constant charge per redraw would miss this curvature.

There is a finite analogue. For fixed $r>0$ and $E=n+2$,
$$
 L_{E+1}-L_E
 = r B(r)+r q^{n-1}
 \big[(\alpha D(r)-F(r))q+\alpha F(r)nr\big].
$$
The excess over $r B(r)$ is positive and strictly decreasing. Subtract
successive increments to obtain
$\alpha r^2 q^{n-1}[(\alpha D(r)-2F(r))q+\alpha F(r)nr]>0$,
using $\alpha D(r)>2F(r)$ at both endpoints of the affine functions.
For any fixed $r\in[0,1]$ the drop rate per epoch under recency is
therefore $(3+r B(r))/32$ in the limit. This is the optimal rate
where the recency certificate applies.

## Restoring absolute costs from continuation differences

Use the [continuation calculation](queue-epochs.md) with $j$ future
epochs. Its two baselines are the values $H_j^+$ starting on a
working route with empty queues after a nonempty mask, and $H_j^0$
starting full after a dead mask. Write
$$
 M_j=31H_j^+ + H_j^0-3j.
$$
The baseline mixture has weights $31/32,1/32$. A copy adds zero in
the first state and three in the second, keeping the same states.
A redraw produces the same baseline mixture for both incoming states.
Let $A_{00,j}$ and $A_{31,j}$ be the weighted redraw rows for empty
and full queues, including the continuation differences. Thus
$$
 M_0=0,\qquad
 M_{j+1}=M_j+\frac r{32}(31A_{00,j}+A_{31,j}-96),\qquad
 L_{j+1}=M_j+A_{00,j}-3 .
$$
The last equality uses the fresh initial sample with empty queues.

In the notation of the continuation calculation, $G_j=Y_j-X_j$ and
$K_j=W_j+5(Z_j-Y_j)$. The rows are
$$
 A_{00,j}=16+K_j+15X_j+5G_j,\qquad
 A_{31,j}=49+30X_j+15G_j.
$$
At $j=0$ all differences vanish. From $j=1$ onward
$K_j=K=4+13r/16$ and the update is
$$
 X_{j+1}=qX_j-rK/32,\qquad
 G_{j+1}=qG_j+r(1+5X_j)/32,\qquad
 X_1=0,\quad G_1=r/32.
$$
Substitution gives $L_2=17+15r$ and, for $j\ge1$,
$$
 L_{j+2}-L_{j+1}=\frac r{32}
 \big(454+16K+190X_j+60G_j\big).
$$

To sum this recurrence define
$$
 \begin{aligned}
 u_j&=K+22X_j,\\
 w_j&=1195K+24640X_j+7260G_j-330,\\
 h_j&=2662L_{j+1}+w_j,\qquad z=22(55264+816K).
 \end{aligned}
$$
Direct substitution gives
$$
 u_{j+1}=qu_j,\qquad w_{j+1}=qw_j+\frac{1650r}{32}u_j,
 \qquad h_{j+1}=h_j+\frac r{32}z .
$$
Hence $w_{n+1}=T w_1+(1650/32)V u_1$ and
$h_{n+1}=h_1+nr z/32$. Subtract and divide by 2662.
The coefficients of $nr$, $1-T$ and $-V$ are respectively
$z/(32\cdot2662)$, $w_1/2662$ and $1650u_1/(32\cdot2662)$.
They simplify to $B(r),D(r),F(r)$ above.

## Uniform finite-horizon error

Let $\eta=e^{-\alpha c}$ and $x=\alpha r$. For any integer $k\ge0$,
$$
 0\le e^{-kx}-(1-x)^k\le kx^2/2.
$$
This follows by factoring the difference of powers and bounding
$e^{-x}-(1-x)$ by $x^2/2$. With $k=E-2$ or $E-3$ the right side
vanishes uniformly on compact intervals as $E$ grows, and
$|e^{-kx}-\eta|\le(E-k)x$. This proves the claimed compact convergence.

For the sharper bound suppose $c\le1/4$ and $E\ge2$.
Since $\log(1-x)\ge-x/(1-x)$ and $Ex\le2$,
$\eta\le T\le e^{-nx}$. Define
$$
 J=2x-T+\eta,\qquad P=c\eta-V-2r .
$$
We have
$$
 \alpha^2 cr(1-\alpha/4)\le J\le \tfrac52\alpha^2 cr,
 \qquad -5\alpha cr\le P\le0 .
$$
Indeed, $J$ is the sum of $e^{-nx}-T$ and the integral of
$1-e^{-s}$ from $nx$ to $Ex$. The first term lies between zero and
$nx^2/2$. Bound the integrand below by $s\eta$ and above by $s$.
The integral of $s$ is $2\alpha^2 r(c-r)$. Use $c/2\le c-r\le c$
and $\eta\ge1-\alpha/4$.
For $P$ use
$$
 P=2r(\eta-1)-nr(q^{n-1}-\eta).
$$
When $n>0$, $0\le q^{n-1}-\eta\le e^{-(n-1)x}-\eta\le3x$.
At $n=0$ that term has zero multiplier.

Let $B_1,D_1,F_1$ denote the coefficients of $r$ in the three affine
functions. Using $15-2B_0-2\alpha D_0+2F_0=-139/8$ gives
$$
 L_E-L(c)+139r/8=
 r(B_1 nr-F_1 V)+D_1r(1-T)+D_0J+F_0P.
$$
The first two terms are nonnegative since $qB_1\ge F_1$ and $V=nrT/q$.
Their sum is at most $(B_1+\alpha D_1)cr$. For the lower bound use
$D_0\alpha^2(1-\alpha/4)-5\alpha F_0=69925/180224>0$.
For the upper bound the total coefficient of $cr$ is at most
$B_1+\alpha D_1+5D_0\alpha^2/2=38037/15488<5/2$.

## What the checks cover

[RareLocal.lean](../../lean/Sea/RareLocal.lean) imports the integer
redraw rows `a00` through `a31` in [QueueBounds.lean](../../lean/Sea/QueueBounds.lean).
For copy and redraw weights $a,b$ put $S=32(a+b)$ and $r=32b/S$
when $S>0$. The theorem `closed_form` proves the identity for
$2662S^{n+1}L_{n+2}$ from those rows, including the restoration of
the stationary baseline. It uses $S-22b$ for $Sq$. Normalizing gives
the displayed formula at rational probabilities. The direct algebra
above applies to real probabilities as well. The analytic bounds and
the interpretation of the rows are proved in prose.

Run [rare_local.py](../../scripts/experiments/rare_local.py) with
assertions enabled. Its independent forward calculation keeps physical
queues, installation, test history ranks and masks. At every $E$ from
1 through 12 it agrees with the formula at 12 distinct rational
probabilities. Both sides have degree at most $E-1$, so this also
checks the whole polynomial for these horizons. The script tests the
signed error at 119 pairs. For $0\le c\le1/4$, `limit(c)` returns
rational endpoints for $L(c)$ using adjacent alternating sums of orders
18 and 19. The width is bounded by
$(D_0+F_0/4)(\alpha/4)^{19}/19!<10^{-15}$.

## Connected nodes

- Uses [What one rare redraw can cost](../../anchors/rare.md)
- Uses [When remembering the last exit test is optimal](queue-epochs.md)
- Enables [How the five redraw checks connect to packet transitions](special.md)
- Enables [A certified interval for the scaled crossing](../hybrid/bracket.md)
- Enables [The held route wins more often even when recency loses fewer offers](stability.md)
- Enables [When can a local sender lose more often and still deliver more?](../../causeways/rare.md)
- Enables [Independent replay and proof boundaries for the fifth cycle](../oracles/rare-audit.md)
- [Research index](../../INDEX.md)

---
id: "proof-spare-hidden"
title: "Ten slots without a redraw announcement"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-spare-frontier", "proof-spare-demo", "hybrid-spare-silent"]
enables: ["causeway-spare"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/HiddenTen.lean", "theorems": ["Routing.HiddenTen.shadow", "Routing.HiddenTen.marks", "Routing.HiddenTen.supports", "Routing.HiddenTen.relaxed", "Routing.HiddenTen.fixed", "Routing.HiddenTen.mixed", "Routing.HiddenTen.either_failure", "Routing.HiddenTen.search", "Routing.HiddenTen.interpolate", "Routing.HiddenTen.floor_five_quarters", "Routing.HiddenTen.at_five_quarters", "Routing.HiddenTen.floor_six_fifths", "Routing.HiddenTen.at_six_fifths", "Routing.HiddenTen.announced", "Routing.HiddenTen.announced_floor", "Routing.HiddenTen.flag_gap"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Ten slots without a redraw announcement

On $K_{2,3}$ with fair exits, the minimum ratio at a floor of $5/4$
is **$1083/355$** whether or not a redraw is announced after slot
one. At $6/5$, the announcement strictly helps. The two calculations
use different segments of the cost curve.

Let $w,u,z$ be the probabilities of testing the third label given
zero, one or two failures among the first two labels in test order.
Pad untested positions without observing their values. Write $x$ for
the mean number of distinct marks minus two, $B$ for mean marked
live omissions per slot and $e$ for additional omissions per epoch
after the opener, excluding the mandatory omission when all three
marks are live. All quantities below are limits along a convergent
subsequence. Deliveries $y$ and failed exits $\phi$ per slot satisfy

$$
 y+B=\phi=1+x/2,\qquad
 4x\le w+2u+z,\qquad z\le8w,\qquad 8x+w+8e\le80B.
$$

The probability of three marked failures is $D=z/8$. The probability
of three marks with two failures is $L_2=(2u+z)/8$. Without an
announcement, the two-failure continuation inequality gives
$9(D+L_2)\le9z+e_2$ where $e_2\le e$. Thus $9u\le27z+4e$.
With $\tau=w+8e$, use this bound, then $u\le1$, then both $u,z\le1$
to obtain

$$
 4x\le\min(57\tau,\ 2+9\tau,\ 3+\tau).
$$

Substitute $\tau\le80B-8x$. The three resulting supporting lines
are

$$
 \boxed{114y\le91\phi+23,\qquad
        360y\le284\phi+77,\qquad
        80y\le56\phi+27.}
$$

For the four attaining rules, the prefix always gets tested and
$8(\phi-1)=w+2u+z$, $80(\phi-y)=16(\phi-1)+w$. For the two middle
rows, test the third label when the indicated trigger occurs or when
a previously known live vacancy was omitted and the queues are
unchanged. Only three residents force all three opening tests, so
$8w=z$. The mixed trigger makes $u=1$ and the two-failure constraint
tight with $e=0$, giving $z=1/3$. Full search instead tests three
on opening whenever a resident remains, giving $8w=6+w$.

| Rule | $(w,u,z)$ | $y$ | $\phi$ |
|---|---|---:|---:|
| Fixed pair | $(0,0,0)$ | $1$ | $1$ |
| Mixed pair triggers | $(1/24,1,1/3)$ | $475/384$ | $83/64$ |
| Either failure count triggers | $(1/8,1,1)$ | $839/640$ | $89/64$ |
| Full search | $(6/7,1,1)$ | $11/8$ | $83/56$ |

Each adjacent pair attains equality on its common line, so a single
initial coin attains each intervening point. Rejections only increase
the cost $2y+\phi$. Each line gives an increasing lower bound on
the ratio as $y$ increases, so the same comparisons apply to floors.

* At $5/4$, use the two middle rows with weights $117/142$ and
  $25/142$. The second line proves optimality and remains valid
  with announcements.
* At $6/5$, mix the first two rows with weights $71/455$ and
  $384/455$. The first line gives the exact ratio $1661/546$.
  With announcements the mixed rule may stop on two fresh failures.
  Its $(w,u,z)=(0,1,0)$ gives $(y,\phi)=(6/5,5/4)$, attaining
  $5y\le4\phi+1$ from the omission bound alone. Its ratio $73/24$
  saves **$1/2184$** per delivery.

[HiddenTen.lean](../../lean/Causeway/HiddenTen.lean) clears the
denominators of these limiting count inequalities. It checks the
three lines, the four corner calculations and their interpolation,
the two floor prices, and the announced comparison. The conditional
probability arguments and policy realization are outside this
arithmetic check.

## Connected nodes

- Uses [Exact delivery and transmission cost on a circuit with one spare relay](spare-frontier.md)
- Uses [Two sources at five quarters, with the flag after slot one](spare-demo.md)
- Uses [A hidden redraw can force the last test](../hybrid/spare-silent.md)
- Enables [Why the best use of a spare relay changes at ten slots](../../causeways/spare.md)
- [Research index](../../INDEX.md)

---
id: "friction-return-low"
title: "Every tight solution can be monotone in the live marks"
state: "S5"
track: "hybrid"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-return", "proof-multi-graph", "oracle-multi-return", "proof-multi-uniform"]
enables: ["sea-return-probe", "oracle-return", "proof-return-unequal", "causeway-return"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/return_low.py", "command": "python scripts/experiments/return_low.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Every tight solution can be monotone in the live marks

**Refuted claim.** With independent bits of common success probability,
one can choose a normalized solution of the [hidden Bellman equations](../proofs/multi-graph.md)
that is tight on some action at every state and nondecreasing when
an unmarked relay becomes known to work.

Take 190 sources with one distinct relay each, or equivalently the
complete graph $K_{190,190}$. Every subset is matchable. Use two slots
per epoch, success probability $s=19/20$, failure probability $q=1/20$
and score $\lambda y-f$ with $\lambda=1/60$. A retry on one failed
relay can warn the sender of a redraw before the other 189 are used.
The warning is worth more than knowing the last relay works.

Let $L$ consist of 189 labels and $i$ be the remaining one. Write $V_-$,
$V_?$ and $V_+$ for the values with $L$ known live and $i$ respectively
failed, unmarked and live. Every normalized solution tight at every state
satisfies
$$
 V_-\ge \frac1{40},\qquad
 V_?=qV_-\ge\frac1{800},\qquad V_+=0 .
$$
Both comparisons in the [small-graph test](../oracles/multi-return.md)
reverse strictly. This is a statement about the value of starting with
information. The optimal long-run score is zero and idling attains it.

## Two bounds on all such solutions

Set $B(F,L)=\lambda |L|-|F|$ and $c=q-s\lambda=41/1200>0$.
A new probe lowers mean $B$ by $c$. On a fresh draw, start with no
marks. Revealing the distinct tests, including the entire first
disagreeing slot, gives $\mathbb E B=-c\,\mathbb E N$ where $N$ is
the number of distinct tests. Each decision to include a bit is made
before seeing that bit. Since the copy reward is at most $B$, the
pair $g=0,B$ satisfies all inequalities. The empty idle hold forces
$g\ge0$.

Normalize $V(\varnothing,\varnothing)=0$. Then
$$
 -|F|/s\le V(F,L)\le B(F,L).
$$
For the upper bound, a positive maximum of $V-B$ must occur away from
the empty state. At a maximizing state take a tight row for $V$.
Every probe has strict slack for $B$. Every hold at a nonempty state
also has strict slack, since either it makes a fresh test or it
forgoes all service of a nonempty live set. Subtracting the inequalities
would make the maximum strictly less than its successor mean.

For the lower bound let $W=V+|F|/s$. The idle hold gives
$W\ge\mathbb E W'$ because the next failed count has mean $q|F|$.
At a minimum all positive-probability idle successors must also be
minimizers. Two idle holds can reach the empty state with positive
probability, so the minimum is zero.

## The two-slot calculation

Write $h=|F|$ and $l=|L|$. A hold opens with $k$ sends. In slot two
repeat these $k$ and add $m$ other labels, $0\le m\le l-k$. Omitting
a repeat cannot improve the fresh mean and loses service. All $h+k$
opening tests agree with probability $q^h s^k$. Thus $B$ as continuation
gives the following upper bound on each hold value
$$
 \lambda(k+m/2)-h-c(h+k+q^h s^k m).
$$
For $h=0$ and $l=189,190$ the maximum is zero, uniquely at $k=m=0$.
The [exact enumeration](../../scripts/experiments/return_low.py)
checks all integer pairs. At 190 live labels there is no probe left
and an idle hold attains zero. With 189 live labels and one unmarked,
the only alternative to these holds is probing $i$.

With $i$ failed, let it retry alone in the opener and use all 189
working relays in slot two on the copy path. A fresh mask forces
those 189 tests only when the retry fails again. The expected fresh
failure count is $q(1+189q)$. By the lower bound just proved,
$$
 V_-\ge \lambda\frac{189}2-1-\frac qs(1+189q)=\frac1{40}.
$$
Thus the probe at the unmarked state is strictly better than every
hold there. This proves all three comparisons.

Starting the finite recursion from zero gives $V_1=B$, since every
known success can be used in both slots and each new probe loses $c$
in expectation. The same enumeration with $B$ as the exact continuation
gives $(V_-,V_?,V_+)=(5231/24000,5231/480000,0)$ in round two. The
script checks 54,626 triples of state and slot counts across the three
cases.

This example is below the [basic price threshold](../proofs/matching-queue.md)
$\lambda=q/s$. A feasible dual can still be monotone, as $B$ shows.
The [complete-graph return argument](../proofs/multi-uniform.md)
also applies. The example rules out a monotonicity proof requiring
tight actions everywhere at every slope.

## Connected nodes

- Uses [Can a sender keep the same schedule after silence?](../../anchors/return.md)
- Uses [An exact certificate for hidden changes on a matching graph](../proofs/multi-graph.md)
- Uses [Does a silent redraw reveal too much to the optimizer?](../oracles/multi-return.md)
- Uses [Two counts price every complete matching graph](../proofs/multi-uniform.md)
- Enables [The loss from forcing a single probe](../sea/return-probe.md)
- Enables [When a failed resident is worth more than a working relay](../oracles/return.md)
- Enables [An exact price criterion with unequal exit probabilities](../proofs/return-unequal.md)
- Enables [Can an unchanged queue hide a reason to switch relays?](../../causeways/return.md)
- [Research index](../../INDEX.md)

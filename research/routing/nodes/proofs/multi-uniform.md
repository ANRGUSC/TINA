---
id: "proof-multi-uniform"
title: "Two counts price every complete matching graph"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-multi-graph", "proof-matching-queue"]
enables: ["proof-multi-four", "proof-multi-complete", "causeway-multi", "friction-return-low", "proof-return-frontier"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/multi_four.py", "command": "python scripts/experiments/multi_four.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Two counts price every complete matching graph

On $K_{m,d}$ the sender can recover the exact limiting cost from a
linear program with $O(d^2m^3)$ constraints, independent of the number
of slots $b$ per epoch. A second, smaller calculation gives the least
cost at capacity. Both work with **hidden redraws**.

Take $1\le m\le d$, $b\ge2$, free changes, optional idling and mandatory
retries in the [matching queue](matching-queue.md). Independent exit
bits work with probability $s\in(0,1)$ on a common draw. Put $q=1-s$.
As $r\to0$ and $Er\to\infty$, use expected deliveries $y$ and attempts
$t$ per slot including recovery, and $f=t-2y$. We maximize $\lambda y-f$
for $\lambda\ge0$.

## A smaller list of holding actions

In the [general reduction](multi-graph.md), let $F,L$ be the sets of
failed and working exits tested since the latest draw. These are true
marks used in the proof. Symmetry reduces them to
$x=(h,l)=(|F|,|L|)$. Write $g$ for the limiting support and $V$ for
the bias. The probe inequality is
$$
 V(h,l)\ge qV(h+1,l)+sV(h,l+1),\qquad h+l<d.                 \tag{1}
$$
A hold describes an epoch on a hypothetical copy using only old marks.
All $h$ residents retry throughout. The only other tests on that copy
are sends to working labels. On a redraw follow the same actions up
to and including the first slot where an outcome differs. Use $V$ at
that point, or at the end if all outcomes agree. Further adaptive
probing cannot increase mean $V$ by (1).

It suffices to consider **strictly increasing** strings
$$
 0\le z_1<\cdots<z_a\le u=\min(m,l),\qquad 1\le a\le b.
$$
Send to a nested sequence of subsets of $L$ of these sizes, then keep
sending to the last subset. In particular the string $(0)$ is allowed.

To see this, start with any sequence of live subsets, and track their
cumulative union. If it would exceed $m$, retain only enough new labels
at the crossing slot to reach $m$ and add none later. On a copy this
can sustain $m$ sends per slot thereafter. On a redraw, up to that
slot the observations agree between the two rules. Conditional on the
tests retained at the crossing, all further tests of the original rule,
even the rest of the same batch, can only lower the expected bias by
(1). Before the crossing repeat every working label already included.
This cannot hurt service, and on every branch still following the
copy those repeated outcomes are fixed. The same reasoning works if
there is no crossing. Finally keep slot one, move any later slot with
no new label to the end, and fill it from the final set. The order and
grouping of new observations are unchanged and service can only rise.
Keeping slot one matters even if $z_1=0$, since the residents speak
first.

For $k$ distinct fresh tests define
$$
 B_k V(h,j)=\sum_{i=0}^k \binom{k}{i}q^i s^{k-i}
                       V(h+i,j+k-i).
$$
The copy delivery rate and mean redraw bias of a string are
$$
 \begin{aligned}
 y_z&=z_a-\frac1b\sum_{i=1}^{a-1}(z_a-z_i),\\
 W_h(z)&= B_{h+z_1}V(0,0)
   +\sum_{i=1}^{a-1}q^h s^{z_i}
      \left[B_{z_{i+1}-z_i}V(h,z_i)-V(h,z_i)\right].
 \end{aligned}                                               \tag{2}
$$
Only one labelled prefix reproduces the old outcomes. Its probability
$q^h s^{z_i}$ has **no binomial coefficient**. On this event the next
batch is compulsory even if the sender would prefer to stop after a
reported draw. Each summand replaces exactly this branch.

Minimize $g$ with $V(0,0)=0$, (1), and
$$
 g+V(h,l)\ge \lambda y_z-h+W_h(z)                             \tag{3}
$$
for every string at every state. The full Bellman equations admit a
solution with equality on some action at each state by the general
reduction. One can work directly on the counts, since both the
rewards and the laws of the successor counts are the same for any
two labelled states with those counts and corresponding actions.
The same communication argument works here. From any state two idle
holds can reach empty marks if all resident exits first work. From
empty marks probes can reach any prescribed counts with positive
probability. Compression preserves the maximizing score, and every
string is itself a legal copy schedule.

## Why omitted working labels can be recovered

Use a Bellman solution with a maximizing action at every state.
Suppose a tight hold uses union $P\subseteq L$, $|P|=z$. Its score is
unchanged at any $(h,j)$ with $z\le j\le l$, so $V(h,j)\ge V(h,l)$.
Let $j_*$ be the **first** such $j$ with equality. For $z\le j<j_*$
no hold can attain $V(h,j)$. Every hold there would also be available
with the same score at $(h,l)$. Thus (1) is tight at every intervening
state. Test distinct labels of $L\setminus P$ in any order until a
failure or until $j_*-z$ have worked. The first failure is visible.
On the all-success branch the original hold is tight again.

This verifies the return condition of the [general reduction](multi-graph.md).
The controller can make these checks sparsely. They reproduce known
successes on a true copy and implement optimal probes after a silent
redraw. No assumption that probes cease once $m$ successes are known
is needed. Thus (1)–(3) give the queue-only support, including policies
that omit live labels and policies that idle.

## Polynomial linear program

There are $(d+1)(d+2)/2$ states. The list of strings at one state has
$\sum_{a=1}^{\min(b,u+1)}\binom{u+1}{a}$ entries. To avoid listing
them, give the state its own variables $D_{i,j}\ge0$ for
$1\le i\le\min(b,u+1)$ and $i-1\le j\le u$. After $i$ slots of the
string let $j$ be its current size. For each possible next size
$j<k\le u$ with $i<\min(b,u+1)$ impose
$$
 D_{i,j}\ge \frac{\lambda(b-i)}b(k-j)
 +q^h s^j\left[B_{k-j}V(h,j)-V(h,j)\right]+D_{i+1,k}.
$$
Replace (3) by the $u+1$ initial inequalities
$$
 g+V(h,l)\ge \lambda j-h+B_{h+j}V(0,0)+D_{1,j},
 \qquad 0\le j\le u.
$$
The extra $k-j$ sends last for $b-i$ slots. The other added term is
precisely the next correction in (2). Backward maximization, with zero
for stopping, gives the least feasible $D$, proving equivalence. There
are $O(d^2m^2)$ variables and $O(d^2m^3)$ inequalities. This counts
rows and variables, with no claim that writing the coefficients is
independent of the bit length of $b$ or $s$.

For a feasible delivery floor $\rho>0$, maximize $\lambda\rho-g$ over
these same inequalities **also varying** $\lambda\ge0$. The result is
the least $f$ at $\rho$ by the supporting-line characterization in the
general reduction. The pooled price is $2+f/\rho$. The
[four-relay calculation](multi-four.md) uses the explicit strings
instead, since there are at most seven per state when $m=2$.

## A separate formula for the full-search endpoint

Put $Y=\mathbb E\min(m,\operatorname{Bin}(d,s))$. To price $y=Y$,
use only the number $h$ of failed residents. Take a word of $d$
independent fresh bits, and let $J$ be the position of its $m$th
success, or $d$ if there are fewer. Define $T(h)$ to count the
failures through position
$$
        \max\{\min(d,h+m),J\}.
$$
The least $f$ at capacity is the stationary mean of the chain
$h\mapsto T(h)$ with independent words at each step.

Indeed, in the occupation form of (1)–(3), observe the chain just
before each hold. After the redraw tests, zero or more probes lead
to the next hold, with at most $d$ probes. This is a stationary chain
under normalized row frequencies. Conditional on its marked outcomes
the unseen bits of the new word are still independent. Thus
$$
 y_z\ \le\ \min(m,l)\ \le\
 \mathbb E[\min(m,l+\operatorname{Bin}(d-h-l,s))\mid h,l].
$$
The right side averages to $Y$. Equality requires $l\ge m$ or
$h+l=d$, and $z_1=\min(m,l)$, at every hold of positive mass. Its
opening size is therefore $\min(d,h+m)$. The subsequent hold cannot
start before the $m$th success or exhaustion. Expose the new bits in
test order and append the unused bits. This gives an independent
fresh word regardless of the adaptive choices. The next failure count
is at least $T(h)$. For a fixed word $T$ is nondecreasing, so coupling
from zero bounds the stationary mean below by the proposed chain's
mean. An all-live word sends every initial count to zero, giving a
unique invariant law and convergence.

For equality, keep using the known working labels up to $m$ and fill
spare sends from untested labels until $m$ work or all are tested.
For the exact transition, stop new tests as soon as the goal is
reached, probing sequentially after the opener. On a silent draw the
opening tests already suffice, since either $m$ work or every label
was tested. This realizes the chain by the return argument above. For
$K_{2,4}$ its stationary mean is $1377/728$.

## Replaying finite instances

The argument for arbitrary rank is a written proof. The [four-relay checker](../../scripts/experiments/multi_four.py) expands the small case into individual schedules. The [complete-graph calculator](../../scripts/experiments/multi_complete.py) checks the reduced inequalities and stationary rates at each requested size. Its [instructions](multi-complete.md) give examples and complexity limits.

## Connected nodes

- Uses [An exact certificate for hidden changes on a matching graph](multi-graph.md)
- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Enables [When to try the fourth relay](multi-four.md)
- Enables [An exact price calculator for any complete matching graph](multi-complete.md)
- Enables [Can a retry on one route save attempts on a different route?](../../causeways/multi.md)
- Enables [Every tight solution can be monotone in the live marks](../friction/return-low.md)
- Enables [When a fifth relay first lowers the price on an asymmetric graph](return-frontier.md)
- [Research index](../../INDEX.md)

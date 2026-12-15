---
id: "sea-multi-drift"
title: "A finite upper bound from the first slot that reveals a redraw"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-multi", "proof-matching-queue", "sea-spare-drift"]
enables: ["proof-multi-twin", "proof-multi-graph", "causeway-multi", "sea-return-probe"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/MultiDrift.lean", "theorems": ["Routing.MultiDrift.Plan.simultaneous", "Routing.MultiDrift.Mean.fair", "Routing.MultiDrift.combine", "Routing.MultiDrift.Certificate.ceiling", "Routing.MultiDrift.Certificate.probes", "Routing.MultiDrift.Certificate.discovery", "Routing.MultiDrift.Certificate.reset", "Routing.MultiDrift.Certificate.redraw", "Routing.MultiDrift.Certificate.flag", "Routing.MultiDrift.Certificate.drift", "Routing.MultiDrift.Certificate.range", "Routing.MultiDrift.Certificate.horizon", "Routing.MultiDrift.Certificate.finite"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H71"]
---

# A finite upper bound from the first slot that reveals a redraw

In the [matching queue](../proofs/matching-queue.md) let all $d$
exit bits be independent with common live probability $s$ on a
draw. Copy the whole mask at each epoch boundary except for a
redraw of probability $r>0$. Start empty on a fresh mask. Changes
are free, idling is allowed, and all residents retry in every slot.
The controller sees its queues before each decision. In particular
it gets no announcement after the first slot. The
[one-slot bound](spare-drift.md) can lose information in this case.

Fix a reward $Z_e$ for epoch $e$, bounded above by $B\ge0$.
One useful choice is $\lambda$ times admissions less failed exits
and rejections, divided by the $b$ slots in the epoch. Then
$B=\lambda d$ suffices for $\lambda\ge0$. Every admitted packet
gets a successful second hop including the terminal drain. Thus
$\mathbb E\sum_e Z_e/E=\lambda y-f$ with $y$ mean deliveries per
slot and $f$ mean attempts in excess of two per delivery, per slot.

## Two checks suffice

Mark only the exits tested since the most recent true draw. Write
$x=(F,L)$ for failed and working marks and $n(x)=|F|+|L|$.
The failed marks are exactly the residents. The proof can track
these marks even when the controller cannot.

* For each unmarked exit $i$, require
  $$
  sV(F,L\cup\{i\})+(1-s)V(F\cup\{i\},L)\le V(x).
  $$
* For each legal **copy schedule** $a$ using only marked exits, let
  $R(x,a)$ be its copy reward. On a fresh mask run that schedule up
  to and including the first slot whose observations differ from the
  copy, or all $b$ slots if they never differ. Start the new marks at
  empty and let $W(x,a)$ be the mean of $V$ at this stopping point.
  Require
  $$
  R(x,a)+W(x,a)\le g+V(x).
  $$

A schedule can have as few as zero admissions in any slot. To compute
$W$, list the first appearances of distinct tests **within this
epoch** slot by slot. Include every entering resident in the first
batch. A test repeated before the first disagreement has a known
answer. If the first of two simultaneous retries changes, both bits
still enter the fresh marks. In contrast, a test scheduled for the
next slot need no longer run.

For $|V|\le M$ put $C=B+|g|+2M$. At every horizon,
$$
\boxed{\displaystyle
 \frac1E\mathbb E\sum_{e=1}^E Z_e
 \le g+rC(d+1)+\frac{2M}{Er}+\frac{Cd}{E}.}
$$
The correction vanishes for fixed graph, reward and certificate as
$r\to0$ and $Er\to\infty$.

## Why the bound survives changes of policy

Fix the private seed and condition on the past including the true
flags through the preceding epoch. Flipping any untested bit since
the last draw would preserve all actions and observations. Therefore
the first test of each such bit still has conditional probability
$s$ of success. Simultaneous new tests can be exposed in a fixed
order. The first inequality applies through any finite sequence of
further tests, including a stop chosen from their outcomes.

Follow the hypothetical copy. Until the first unmarked test, every
outcome on this path is determined. There are two cases.

1. No new test occurs. The copy preserves $x$ and earns $R(x,a)$.
   On a redraw the observations force the same actions through the
   whole first disagreeing slot. Any later tests give conditional
   mean end potential at most $W=W(x,a)$.
2. The copy makes a new test. Its first such decision is certain
   before the bit is seen, even if the decision comes in the last
   slot. The copy gains at least one mark and its mean end potential
   is at most $V(x)$. On the redraw side allow arbitrary probes from
   empty and use $W=V(\varnothing,\varnothing)$.

Write $x'$ for the end state and $D_e$ for the redraw indicator.
In both cases
$$
 \mathbb E[(V(x')-V(x))/r\mid\text{past}]\le W-V(x).
$$
One can use a dummy first flag with the same probabilities, since
the initial empty state requires sampling fresh bits on both branches.
Also, path by path,
$$
 Z_e-C(n(x')-n(x))\le g+V(x)-W+C(d+1)D_e .
$$
This is the schedule check on a settled copy. On any other copy one
additional mark covers the entire possible deficit, since $W\le M$.
A redraw can also erase up to $d$ marks. Adding the two inequalities
in expectation and summing cancels every interior value of
$V/r-Cn$. Its range is at most $2M/r+Cd$, including on a final
incomplete stretch of copies. Finally average over the seed.

## Scope of the formal proof

[MultiDrift.lean](../../lean/Sea/MultiDrift.lean) uses finite trees
with integer masses. The flag masses have ratio $P:Q$ and new bits
have ratio $U:D$, so $r=Q/(P+Q)$ and $s=U/(U+D)$. A common multiplier
clears the denominators of all rewards, potentials and intermediate
means in a rational instance.

* `Plan.simultaneous` checks consumption of each entire batch and the
  decision whether to continue. `Mean.fair` verifies the finite
  evaluator that pads fair-bit branches to a common depth.
* `Certificate.probes` averages the required tests exactly and the
  optional tests by inequality. `discovery`, `reset` and `redraw`
  account for the changes in marks. `flag` cancels $W$ and `drift`
  combines the two possible kinds of copy.
* `horizon` retains the actual initial potential. `finite` gives the
  displayed bound after division by the positive tree mass, epoch
  count and $(P+Q)Q$.

The graph supplies the schedule menu, rewards, mark counts and legal
new tests. The file checks the implication from the two local tests
to the finite bound for every tree in this model. The conditioning
argument embedding queue histories, the packet accounting and the
real-valued limit are mathematical arguments above.

## Connected nodes

- Uses [What can one group learn from another group's retries?](../../anchors/multi.md)
- Uses [Exactly which source rates cost three attempts on a graph?](../proofs/matching-queue.md)
- Uses [A finite price certificate for hidden redraws](spare-drift.md)
- Enables [The value of a third automatic retry on a shared clock](../proofs/multi-twin.md)
- Enables [An exact certificate for hidden changes on a matching graph](../proofs/multi-graph.md)
- Enables [Can a retry on one route save attempts on a different route?](../../causeways/multi.md)
- Enables [The loss from forcing a single probe](return-probe.md)
- [Research index](../../INDEX.md)

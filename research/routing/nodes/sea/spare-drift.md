---
id: "sea-spare-drift"
title: "A finite price certificate for hidden redraws"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-matching-queue", "anchor-spare"]
enables: ["oracle-spare", "proof-spare-demo", "sea-multi-drift"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/SpareDrift.lean", "theorems": ["Routing.SpareDrift.blend", "Routing.SpareDrift.probes", "Routing.SpareDrift.Certificate.later", "Routing.SpareDrift.Certificate.opening", "Routing.SpareDrift.Certificate.reset", "Routing.SpareDrift.Certificate.slot_sum", "Routing.SpareDrift.Certificate.drift", "Routing.SpareDrift.Certificate.range", "Routing.SpareDrift.Certificate.horizon", "Routing.SpareDrift.Certificate.finite"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H65"]
---

# A finite price certificate for hidden redraws

A lower bound on the cost of every [matching queue](../proofs/matching-queue.md)
policy can be checked one **new relay test** and one **first-slot
matching** at a time. There is no restriction on when the sender stops
probing. The bound even permits a redraw announcement immediately
after the first slot. This relaxation matters when a controller with
queue observations alone cannot tell whether a redraw occurred.

## What to check

Use any finite bipartite graph with $d$ relays, $b$ slots per epoch
and $E$ epochs. Each redraw gives independent live bits of probability
$s$. The first epoch starts fresh. Each later epoch redraws with
probability $r>0$ and otherwise copies the preceding mask. Mark every
relay tested since the last draw. Before each decision write the state
as $x=(K,T)$, with failed residents $K$ and marked live labels $T$.
Let $k=|K|$, $n(x)=|K|+|T|$ and $u(x)$ be the maximum size of a
matching to $T$.

Choose $F,L\ge0$. Charge $F$ per rejection or failed exit and
subtract $L$ per admission. This gives the total score
$Z=F(\mathcal T-2Y)-LY$, where $\mathcal T$ counts all attempts
and $Y$ all deliveries including the final drain. Each admission
eventually delivers and pays for exactly one successful hop of
each kind.

Choose an epoch bound $H$ and a potential $V$ with $|V|\le M$.

1. **One new test.** For each unmarked relay $i$, require

   $$
   V(K,T)\le sV(K,T\cup\{i\})+(1-s)V(K\cup\{i\},T).
   \tag{1}
   $$

2. **One opening action.** For a set $I$ of first-slot tests let
   $W(I)$ be the mean of $V$ after testing exactly $I$ from empty
   marks on a fresh mask. For each matchable subset $A\subseteq T$,
   including the empty set, require

   $$
   H+V(x)\le Fb k-L\bigl(|A|+(b-1)u(x)\bigr)+W(K\cup A).
   \tag{2}
   $$

The first slot always tests the residents. The set $A$ contains
admissions, so any rejected first hops only raise the score. An
opening action that tries unmarked labels on a copy needs no test
in (2). One may replace $W$ by a certified lower bound at least
$-M$, provided the bound applies also to those actions.

Set $C=|H|+2M+b(F+L)d$. Then at every horizon,

$$
\boxed{\displaystyle
\mathbb E Z\ \ge\ E H-E r C(d+1)-\frac{2M}{r}-Cd.}
\tag{3}
$$

For fixed graph and epoch length, write $y=\mathbb E Y/(bE)$ and
$f=\mathbb E(\mathcal T-2Y)/(bE)$. Along $r\to0$, $Er\to\infty$,
every limiting pair satisfies $F f-Ly\ge H/b$.

## Why the certificate survives adaptation

Condition on the independent seed, the past observations and the flags
up to the preceding epoch. If a bit has never been tested since its
draw, changing it preserves every observation and decision since then.
Consequently each new test has conditional success probability $s$.
Multiple simultaneous tests can be exposed in any fixed order.
Repeated conditioning applies (1) to the whole continuation, including
a decision to make no further tests. At the first slot the controller
chooses the same action on a copy and on a redraw. For its full test
set $I$ and end state $x'$ this gives

$$
\mathbb E[V(x')\mid x,\text{history and action}]
\ge (1-r)V(x)+r W(I).
$$

A dummy flag of the same law works at the initial empty state.
Both branches then sample the same new bits.

Write $Z_e$ for the epoch score and $D_e$ for its redraw indicator.
Pathwise,

$$
Z_e+C\bigl(n(x')-n(x)\bigr)
\ \ge\ H+V(x)-W(I)-C(d+1)D_e.
\tag{4}
$$

On a copy with no new tests, all $k$ residents fail each slot.
After the opener there are at most $u(x)$ admissions per slot, so
(2) applies. A copy exposing even one new bit increases $n$ by at
least one. Then $Z_e\ge-bLd$ and $C$ covers the full possible deficit.
A redraw can also erase at most $d$ marks, accounting for $d+1$.
Equivalently, with $N$ redraws there are at most $d(1+N)$ epochs
that add a mark on a copy and at most $N$ other exceptional epochs.

Add the conditional mean change of $V/r$ to (4). The two appearances
of $W(I)$ cancel. The resulting potential $V/r+Cn$ has range at most
$2M/r+Cd$. Summing proves (3), including a truncated final stretch.
The seed can now be averaged out.

## Formal scope

[SpareDrift.lean](../../lean/Sea/SpareDrift.lean) works with finite
weighted histories. The model supplies the graph-dependent actions,
counts, legal probes and two first-test lists. The conditions on these
data are that a new test increases the number of marks, all counts
are bounded by $d$ apart from rejections, and without a new test the
number of admissions is at most the matching rank. The queue argument
above supplies these facts and the conditional bit laws.

A history branches on flags with masses in ratio $P:Q$ and on each
new probe with masses in ratio $U:D$. Its continuation can vary at
every leaf. The theorem `probes` propagates a local inequality over the
whole batch. A second copy of this argument uses a table of conditional
lower bounds on $V$ for the remaining first-slot probes. Exact
conditional means always give such a table. Theorems `later`,
`opening` and `reset` establish the charges in (4). Theorems
`slot_sum`, `drift`, `horizon` and `finite` combine them and prove
(3) after clearing denominators, with $r=Q/(P+Q)$.
For a rational law, prices and potential, take a common scale for the
finitely many conditional means and use integer leaf masses. The
real-valued argument and passage to the limit are given above.

## Connected nodes

- Uses [Exactly which source rates cost three attempts on a graph?](../proofs/matching-queue.md)
- Uses [When does a first-slot wait save attempts?](../../anchors/spare.md)
- Enables [A hidden redraw changes the first corner of the one-spare boundary](../oracles/spare.md)
- Enables [Two sources at five quarters, with the flag after slot one](../proofs/spare-demo.md)
- Enables [A finite upper bound from the first slot that reveals a redraw](multi-drift.md)
- [Research index](../../INDEX.md)

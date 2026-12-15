---
id: "proof-return-unequal"
title: "An exact price criterion with unequal exit probabilities"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-multi-graph", "proof-spare-circuits", "sea-return-rank", "sea-return-probe", "friction-return-completion", "friction-return-low"]
enables: ["proof-return-rank"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/ReturnRank.lean", "theorems": ["Routing.ReturnRank.Fresh.batch", "Routing.ReturnRank.rank", "Routing.ReturnRank.gates", "Routing.ReturnRank.extra", "Routing.ReturnRank.Batch.onSuccess", "Routing.ReturnRank.Batch.later", "Routing.ReturnRank.Batch.mismatch", "Routing.ReturnRank.Batch.loss", "Routing.ReturnRank.Pair.both", "Routing.ReturnRank.Pair.opener", "Routing.ReturnRank.Pair.inner", "Routing.ReturnRank.Pair.outer", "Routing.ReturnRank.Pair.payment", "Routing.ReturnRank.Extension.hold", "Routing.ReturnRank.Extension.signs", "Routing.ReturnRank.Extension.finite", "Routing.ReturnRank.Extension.stationary", "Routing.ReturnRank.Extension.forget"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# An exact price criterion with unequal exit probabilities

A failed retry costs one unit per slot. How many tests can a sender afford to make if the relay works instead? The answer gives a sufficient test for exact prices even on graphs with unequal relays.

Let the feasible relay sets form a finite matroid of
rank $M\ge1$. With independent bits of common live probability
$s\in(0,1)$ the [hidden labelled program](multi-graph.md) is exact
whenever
$$
                    (1-s)(M-1)\le1.                         \tag{1}
$$
This includes rank two for every $s$, rank four at $s=2/3$ and
rank eleven at $s=9/10$. A [stronger common-law result](return-rank.md) reaches higher ranks. The number of relays can be arbitrarily large
at each such rank. The controller needs no signal after opening.

Use unit buffers, free changes, optional idling and compulsory retries.
Each fresh mask is independent of the past. Within an epoch of $b\ge2$
slots the mask is constant. At each later epoch it redraws with
probability $r$ and otherwise copies. After terminal recovery let $y$
and $f$ be the expected rates of deliveries and failed exits per slot.
Take $r\to0$, $Er\to\infty$ over $E$ epochs. The result covers every
score $\lambda y-f$ with $\lambda\ge0$ and the minimum price
$2+f/y$ at every feasible positive limiting floor.

For unequal independent probabilities $0<s_i<1$, remove unusable
labels, put $c_i=(1-s_i)/s_i$ and replace (1) by
$$
 \max_{a,D:\ a\notin D,\ \{a\}\cup D\ \mathrm{feasible}}
                 s_a\sum_{j\in D} c_j\le1.                    \tag{2}
$$
In particular $(\max_i s_i)(\max_i c_i)(M-1)\le1$ suffices.
With common probabilities the maximum in (2) is exactly the left side
of (1). These are sufficient conditions. A failure of (1) or (2)
does not establish a gap.

## Use a working label to listen for a change

Write $x=(F,L)$ for the disjoint sets of failed and working marks since
the latest true draw. Let $i$ be unmarked. Write $x^-$ for the state
adding $i$ to $F$ and $x^+$ for the state adding it to $L$.
Take a Bellman solution $g,V$ with some tight row at every state.
By the [one-probe estimate](../sea/return-probe.md), forcing a test
of an unmarked $j$ lowers the mean continuation by between zero and
$c_j$. A simultaneous batch can be exposed in any fixed internal order,
always finishing the entire batch.

Consider any hold at $x^-$ with working sends $A_1,\ldots,A_b$.
Its compulsory opening tests are $F\cup\{i\}\cup A_1$. At $x^+$
use the following different hold.

1. If $A_1$ is nonempty, open with $O=A_1$. Otherwise open with
   $O=\{i\}$.
2. Extend $O$ to a basis $B$ of $L\cup\{i\}$ and use $B$ in every
   later slot on the copy path.

Every old $A_j$ was feasible inside $L$. The new hold sends at least
as many working labels in each slot and saves one failed retry per
slot. Its copy score rises by at least one.

The new opening tests $F\cup O$ form a subset of the old opening
tests. On the fresh mask, reveal this subset first, then any remaining
old opening tests, then the rest of the old tree up to its stopping
rule. This exposes the old simultaneous opener in full before making
any decision. By the probe inequalities the mean immediately after
the new opening is at least the old mean at the end of the entire
tree. This comparison allows arbitrary switching, delays and repeated
tests in the old schedule.

The new hold can lose continuation only by proceeding to its second
batch. It does so with probability
$$
 p=\prod_{j\in F}(1-s_j)\prod_{j\in O}s_j .
$$
The only new labels tested then are $D=B\setminus O$. Later repeats
reveal nothing further. Since $O$ is nonempty, choose $a\in O$.
Then $p\le s_a$ and $\{a\}\cup D$ is feasible. Thus the total expected
loss beyond opening is bounded by
$$
                  p\sum_{j\in D}c_j\le1
$$
by (2). The saved retry pays that entire amount. Consequently every
hold at $x^-$ has a hold at $x^+$ with at least the same copy reward
plus mean fresh continuation. This argument uses a basis extension
only for service. It never assumes a fresh test of the extension is
[free of information cost](../friction/return-completion.md).

## From holds to every optimal action

First prove $V(x^-)\le V(x^+)$ by induction on the number of labels
other than $i$ still unmarked. If a tight action at $x^-$ is a hold,
apply the comparison above and the hold inequality at $x^+$. If it
probes $j$, the same probe is available at $x^+$. Its two probabilities
agree by independence and the comparison holds at both children by
induction.

Now prove $V(x)\le V(x^+)$ by the same induction. A tight hold at
$x$ can be used unchanged at $x^+$. A tight probe of another label
can be coupled as before. If probing $i$ is tight, then
$$
 V(x)=(1-s_i)V(x^-)+s_iV(x^+)\le V(x^+).
$$
The probe inequality also gives $V(x^-)\le V(x)$. Thus **every**
everywhere-tight solution has both signs under (2).
The proof works unchanged with a discount on fresh continuations,
since that only reduces the possible loss charged to the saved retry.
It also applies to finite backward recursion from zero, using the
one-probe estimate at the preceding round. No claim of monotonicity
at unrestricted rank is needed.

## What to do when nothing changes

For any tight hold at $(F,L)$ let $P$ be the union of its working
sends. The same hold with exactly the same copy reward and fresh
transition is legal at $(F,P)$. Its inequality gives
$V(F,P)\ge V(F,L)$. Adding the omitted live marks one at a time gives
the reverse inequality. Thus **the same hold is tight immediately
after a silent redraw**. This applies to every tied hold, including
ones different from the two-batch comparison schedule above.

Use the [queue implementation](multi-graph.md) with an empty sequence
of rechecks. Keep the hold on agreement. On a mismatch, finish that
whole slot, use only this epoch's outcomes as new marks and follow
tight probes to a new hold. A silent redraw may erase unused marks
without changing the chosen schedule. Further silent draws leave
that schedule tight again. In the ideal process at each draw, resolve
the probes instantly. The tight equalities telescope after dividing
the bias increments by $r$. To implement the probes in real slots,
scan at the start of chunks of $\lceil r^{-3/2}\rceil$ epochs and
allow a bounded response after each observed change. At fixed graph
and $b$, a draw during startup or two draws within the response window
have probability $O(r+r^2\lceil r^{-3/2}\rceil)$ per chunk. Outside
these events the settled actions agree with the ideal ones after
bounded setup and recovery. Bounded rewards and the potential endpoints
give vanishing average error $O(\sqrt r+1/(Er))$.

The [labelled converse and existence argument](multi-graph.md)
supplies a stationary solution tight at every state and bounds every
history-dependent queue policy by $g$. Therefore the limiting support
is $g$ for all $\lambda\ge0$. Convexity and closure give the minimum
failed rate at a feasible floor $\rho>0$ as
$\sup_{\lambda\ge0}(\lambda\rho-g(\lambda))$, including capacity by
an interior limit. Mixing with silence makes the least failure-to-delivery ratio nondecreasing in the floor. Dividing by $\rho$ and adding two yields the price.
The argument places no lower bound on the slope. The
[large-rank reversal](../friction/return-low.md) lies outside (1).

For the precise [scope of the Lean comparison](../sea/return-rank.md), the paired trees come from ordering the simultaneous opener with the smaller test set first. Give the branch on which $a$ fails zero budget. The success branch uses the sum in (2).

## Connected nodes

- Uses [An exact certificate for hidden changes on a matching graph](multi-graph.md)
- Uses [One spare on a graph](spare-circuits.md)
- Uses [Paying for additional tests with a saved retry](../sea/return-rank.md)
- Uses [The loss from forcing a single probe](../sea/return-probe.md)
- Uses [Every costless test set can be extended to a basis at no loss](../friction/return-completion.md)
- Uses [Every tight solution can be monotone in the live marks](../friction/return-low.md)
- Enables [A return theorem through rank five for fair exits](return-rank.md)
- [Research index](../../INDEX.md)

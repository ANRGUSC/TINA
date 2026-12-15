---
id: "proof-matching-queue"
title: "Exactly which source rates cost three attempts on a graph?"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-16"
depends_on: ["proof-ledger", "proof-queue-rate"]
enables: ["proof-aged-graph", "proof-matching-held", "causeway-rate", "proof-joint-graph", "oracle-rate-audit", "anchor-spare", "proof-spare-circuits", "sea-spare-drift", "proof-spare-count", "proof-spare-demo", "proof-spare-corr", "sea-multi-drift", "proof-multi-twin", "proof-multi-cross", "proof-multi-four", "proof-multi-limit", "proof-multi-uniform", "proof-return-gap", "proof-return-flag", "proof-return-rank", "sea-age-store", "proof-age-series", "proof-age-mask"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/MatchTests.lean", "theorems": ["Routing.MatchTests.sum_eq", "Routing.MatchTests.tested", "Routing.MatchTests.identity", "Routing.MatchTests.omission_cost", "Routing.MatchTests.telescope", "Routing.MatchTests.copies", "Routing.MatchTests.additions", "Routing.MatchTests.stretch", "Routing.MatchTests.competition", "Routing.MatchTests.vector", "Routing.MatchTests.premium", "Routing.MatchTests.strict", "Routing.MatchTests.aggregate", "Routing.MatchTests.complete"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/matching_queue.py", "command": "python scripts/experiments/matching_queue.py", "last_exit_code": 0}]}
extension_hooks: ["H62"]
---

# Exactly which source rates cost three attempts on a graph?

**With independent fair exits, a maximum matching of size $m$ buys
$m/2$ deliveries per slot at the lowest limiting cost of three attempts
per delivery.** Higher rates, whenever feasible, cost strictly more.
Sources can wait without changing routes and can coordinate every slot
using their whole queue history.

On the complete graph with two sources and three relays, the two
sources can get rates $(3/4,1/4)$ at cost three. The third relay
can raise total service from 1 to $11/8$ per slot, but using it to
exceed 1 forces a strictly positive cost premium. One source and two
relays give the corresponding rates $1/2$ and $3/4$.

## Model and exact region

Use any finite bipartite graph with at least one edge, consisting of sources and $d$ relay queues, each
holding one packet. There is one offer per source per slot. A matching
selects first hops. A source may wait, losing its offer without a
transmission. A transmission to a full relay costs one rejection.
Each occupied relay then tries its exit once, even on idle or setup
slots. Failures remain. Every final resident drains in one attempt.
We can equivalently give each source one place, retaining its head
packet on a wait and dropping new arrivals when full. Arrival before
the next choice guarantees the same available packet count. Count
deliveries by source and leave unsent source packets out of recovery.

There are $E$ epochs of $b\ge2$ slots, $H=bE$. On the first epoch
and each independent redraw, exits work independently with common
probability $0<s<1$. Each later epoch redraws with probability $r$
and otherwise copies the entire preceding mask. All exits remain
constant within the epoch. The sender sees pre-offer queues, remembers
its actions, and has independent private randomness. No current
innovation or untested exit is revealed. The upper bounds even allow
the sender to learn each redraw flag **after** the first slot of its
epoch. First-hop changes can be free or take one setup slot at the
changing source, including on resumption if desired.

Let $Y_i$ count deliveries, $Y=\sum_iY_i$ and $T$ count all attempts.
Use rates $\mathbb E Y_i/H$ per slot. Let $r\to0$, $Er\to\infty$,
with the graph and $b$ fixed. Consider positive total limiting delivery
rate. The least possible limiting ratio is
$$
 C=2+\frac{1-s}{s}
$$
whenever there is at least one edge. Here is the exact set of
**limiting floors** achievable at that cost. A floor allows a vanishing
shortfall in each rate. For $w_i\ge0$ let $M_w(U)$ be the greatest
sum of source weights in a matching using only relays in $U$. Call
$D$ matchable if some matching covers all of $D$. For a fresh live
set $X$ put
$$
 h(w)=\max_{D\ \mathrm{matchable}}\mathbb E M_w(D\cap X).
$$
Assume at least one edge. A nonnegative floor vector $x$ is achievable at cost $C$ exactly
when
$$
 \boxed{w\cdot x\le h(w)\quad\text{for every }w\ge0.} \tag{1}
$$
Any floor violating a test by a fixed amount forces a strictly
positive premium, if feasible. In particular $h(\mathbf1)=sm$.
Without the cost constraint replace $h(w)$ by $\mathbb E M_w(X)$.
The distinction is whether to choose a matchable set of relay labels
**before** seeing the fresh live set. The assignment to sources can
still change after seeing which relays work.

## An identity for arbitrary adaptive waiting

For analysis, mark every exit tested since the latest draw, clearing
the marks just before the first slot of each fresh epoch. A test is
an actual exit attempt. Let $B$ count, over slots, marked live relays
left untested in that slot, using marks from before its service.
Write $J$ for first-hop rejections, $F$ for failed exits, $R$ for
terminal residents and $A$ for total exit tests before recovery.

Condition on flags so far, the seed and the observed history before
service. Every unmarked bit still has its original Bernoulli law.
Indeed changing any of these bits in the most recent draw preserves
every earlier observed queue and choice since that draw. Every marked
failed relay still holds a resident and is tested. Consequently, among
the untested relays the conditional expected live count equals $s$
times their number plus $1-s$ times the marked live omissions.
Subtract from the unconditional mean $sd$ per slot to get
$$
 \mathbb E(Y-R)=s\mathbb E A-(1-s)\mathbb E B.
$$
Use $F=A-Y+R$ and the [two-hop ledger](ledger.md) to obtain
$$
 \boxed{\mathbb E(T-CY)=\mathbb E J+
           \frac{1-s}{s}\,\mathbb E(B-R).} \tag{2}
$$
This holds at every horizon and redraw probability. Since $R\le d$,
every positive-rate sequence costing $C+o(1)$ has
$\mathbb E B=o(H)$. Active idling between two tests is included.
Independence within a redraw is essential to this proof. The
[three-relay correlated law](queue-rate.md) has a different posterior.

## Why changing the set of tested relays cannot evade (1)

Here is a finite inequality for $0<r<1$, $p=1-r$. Normalize
$0\le w_i\le1$. Then
$$
 \frac{\mathbb E\sum_i w_iY_i}H
 \le h(w)+\left(\frac b p+\frac{b}{(b-1)s^d}\right)
           \frac{\mathbb E B}H
      +\frac d{Er}+\frac{d(1+(E-1)r)}H . \tag{3}
$$

**The first test set.** Let $I_j$ be the set tested in the first
slot of epoch $j$. This set is fixed before its innovation, since
every old resident tries and every admission to a vacant relay tries.
Let $D_j$ be $I$ at the most recent draw, counting the initial epoch.
Let $S_j$ contain all labels tested from that draw through the end
of epoch $j$. Thus $D_j\subseteq S_j$. Write
$a_j=\mathbb E|I_j|$, $z_j=\mathbb E|D_j|$. Independence gives
$z_1=a_1$ and $z_j=pz_{j-1}+ra_j$ thereafter, hence
$$
 \sum_j(a_j-z_j)=\frac p r(z_E-z_1)\le pd/r.
$$

**Later additions.** On a copy, each label in $S_{j-1}$ missing
from $I_j$ is a marked live omission in that first slot. The copy
flag is independent of both sets. Thus
$p(\mathbb E|S_{j-1}|-a_j)\le\mathbb E B_{j,1}$ for $j\ge2$,
where $B_{j,1}$ counts that slot's omissions. Sum, allowing $d$ for
the final set and using $d+pd/r=d/r$. This gives
$$
 b\sum_j\mathbb E|S_j\setminus D_j|
 \le b\mathbb E B/p+bd/r.
$$

**Competition for the same source.** Write
$\delta(D)=|D|-M_{\mathbf1}(D)$. Condition on the draw dates and
the history just before a draw. The first test set $D$ is then fixed.
With probability $s^d$ all exits work on this draw. After the first
slot all queues are clear, so at most $M_{\mathbf1}(D)$ of these
marked live relays can be tested in any later slot before the next
draw. The same reasoning applies to the last, possibly truncated
stretch. Each stretch has at least $b$ slots. Therefore
$$
 b\sum_j\mathbb E\delta(D_j)\le
 \frac b{(b-1)s^d}\mathbb E B .
$$

**Count the admissions.** On a constant stretch at most $d$ admissions
target blocked exits. Each such lane stays full. At each slot in
epoch $j$, weighted admissions to working exits are at most
$M_w(D_j\cap X_j)+|S_j\setminus D_j|$. Delete $\delta(D_j)$ labels
to leave a matchable subset of $D_j$, chosen from its labels and
the graph alone. This costs at most $\delta(D_j)$ in matching weight.
Given the latest draw date, the set chosen at its first slot is
independent of that draw's mask. Its expected weight after restriction
to live labels is at most $h(w)$. Add the preceding bounds and count
every admission as a delivery to prove (3). With no price constraint
the direct per-slot upper bound is $M_w(X_j)$ plus the same blocked
admission allowance. Equations (2) and (3) give the strict premium
whenever a limiting floor violates (1).

## A stronger total-rate bound, including fixed persistence

For $d\ge1$ put $K=b/p+b/((b-1)s^d)$ and $y=\mathbb E Y/H$.
Every slot tests at most
$|S_j|\le m+\delta(D_j)+|S_j\setminus D_j|$ exits. Hence
$\mathbb E A/H\le m+K\mathbb E B/H+d/(Er)$. Use the success
identity preceding (2) to get
$$
 y\le sm+(sK-1+s)\frac{\mathbb E B}H+\frac{sd}{Er}+\frac dH .
$$
The coefficient $sK-1+s$ is positive. At positive $y$, (2) gives
$$
 \frac{\mathbb E T}{\mathbb E Y}\ge C+
 \frac{1-s}{sy}\left(
 \frac{(y-sm-sd/(Er)-d/H)_+}{sK-1+s}-\frac dH\right). \tag{4}
$$
There is no error proportional to $r$ here. For each **fixed**
$0<r<1$, the same aggregate threshold $sm$ holds as $E\to\infty$
if waiting preserves the installation. Keep a maximum matching,
sending to vacant members and waiting at full ones. Without setup
this gives exactly $smH+(1-s)m$ expected deliveries, $B=J=0$.
One initial setup changes the counts by a bounded amount. For the
two-source complete example with $b=3$, $s=1/2$, $r\to0$ and
$Er\to\infty$, a total floor of $5/4$ forces limiting inferior
cost at least $3+1/35$. The premium follows from $K\to15$.

## Attainment with actual queue observations

Fix a maximizing $D$ and a matching covering it. Never send outside
$D$. First test every relay of $D$ by sending to its vacant members
using this matching. Occupied ones retry automatically. The next
queue vector on $D$ identifies exactly the live subset at that test.
Choose a maximum-weight matching on that subset covering **all** of
it. This is possible because a matching failing to cover it has an
augmenting path, whose flip retains all previously matched sources
and adds one of nonnegative weight. Repeat until the observed queue
vector on $D$ changes, then restart the test. Use an idle setup slot
before each new matching if needed. After setup take the same test
or service step, checking vacancies again to avoid rejections.

On each constant stretch, a bounded number of slots suffices to settle
from any phase of this rule. In a repeated service phase with the
expected queue vector, every label in $D$ is tested, so one such
slot exposes any discrepancy. A new test, its observation and two
possible setups then suffice. A stretch entering during a test or
setup needs at most one further restart. Thus all but $O(1+Er)$
slots in expectation attain the desired weight. On settled slots
every relay of $D$ is tested, so $\mathbb E B=O(1+Er)$ and $J=0$.
By (2) the cost tends to $C$ at positive limiting rate.

The finite list of choices of $D$ and covering assignments for each
live subset gives a finite collection of limiting vectors. Private
initial randomization gives their convex hull. Its downward closure
in the nonnegative orthant is specified by (1), by separation using
nonnegative weights. This proves sufficiency. For unrestricted cost,
use a test of each reachable relay in turn at the start of blocks of
$\lceil r^{-1/2}\rceil$ epochs. A resident always tests itself. In
the absence of redraws these tests identify all live relays. Then
use a maximizing matching for the rest of the block. The fraction
of slots lost to tests, setups, incomplete final blocks and blocks
with a redraw is $O(\sqrt r+1/(E\sqrt r))$. Separation gives the
unrestricted assertion.

For the two-source complete example choose two relays in advance
and give the first source priority. It serves whenever either works,
and the second serves when both work. With all three available the
expected unrestricted matching size is $(3+6+2)/8=11/8$.

## Reproduction

The [exact replay](../../scripts/experiments/matching_queue.py)
checks 768 support calculations on all 64 graphs with two sources
and three relay labels. It optimizes six signed scores separately
over causal trees in 12 cases on three graphs, including one with
neighborhoods $\{A,B\}$ and $\{B,C\}$. Every matching, the empty
one included, is available each slot. The rule learns the flag
after the first slot. Its state records the occupied set, the set
tested since the latest draw and that draw's first test set.
These suffice since all untested bits are still independent.
The two extrema of the residual in (2) are both zero. The other
four checks cover later additions, unmatched labels, weighted live
admissions and the terminal saving relative to $C$. These are
finite tests without setup. The general proof and limits are above.

## Exact vectors, including unequal traffic shares

An individual source can receive more than its floor under (1).
For an **exact** nonzero limiting vector at cost $C$, test all signed
$|w_i|\le1$ and replace $M_w(D\cap X)$ in $h$ by the best weight
among matchings **covering every relay** in $D\cap X$. This change
is necessary and sufficient.

For necessity retain the argument of (3) through the competition
bound. In each slot delete admissions outside the pruned set of live
labels, charging at most one per deleted admission as before, even
for negative weights. Extend the retained matching to cover every
live label in that pruned set. Every augmentation preserves the old
sources and costs at most one in signed weight. A missing live label
of that set either accounts for a marked omission, or served an
entering resident in the first slot of the stretch. Such residents
cost at most $d$ per stretch. Thus add $\mathbb E B/H$ and another
$d(1+(E-1)r)/H$ to the right side of (3) with this new $h$.
Both terms vanish at the least cost. Sufficiency follows by ordinary
convex separation using all signed directions. The construction
above can use any full covering assignment on each live subset,
including a signed maximizer.

For instance on the complete two-source example, $(3/4,0)$ is a
floor at cost three. It cannot be the exact rate vector at that
price. With the second source silent in the limit, a preselected
pair with both relays live would require service from the second
source, so a positive mixture weight on any pair is impossible.
One preselected relay gives the first source at most $1/2$.

## Formal scope

[MatchTests.lean](../../lean/Sea/MatchTests.lean) clears denominators
for arbitrary finite counts. With live and blocked weights $L,D$,
`omission_cost` sums the unmarked conditional moments and proves
$LT+DR=(2L+D)Y+LJ+DB$ on a common expectation scale.
Theorems `telescope`, `copies` and `additions` give the bound
$\mathbb E B/p+d/r$ for later additions. Theorems `stretch`,
`competition` and `vector` combine the all-live charges and weighted
admission bound into (3). Theorems `premium` and `strict` convert
excess above the finite allowances, including terminal residents,
into an attempt premium. Theorem `aggregate` sums the live
marginals on a matchable set. Theorem `complete` checks all eight
masks and all choices of labels on the complete two-by-three graph.
The conditional laws, graph arguments, policy construction and
limits are proved in prose.

## Connected nodes

- Uses [Account for every attempt on arbitrary directed walks](ledger.md)
- Uses [The optimal queue sender has three operating regimes](queue-rate.md)
- Enables [A graph scaling law for stale reports](aged-graph.md)
- Enables [The full cost and delivery boundary for a held matching on any bipartite graph](matching-held.md)
- Enables [The price of a delivery guarantee](../../causeways/rate.md)
- Enables [One spare relay gives simultaneous improvements at large report ages](joint-graph.md)
- Enables [Replaying the delivery-floor and graph results](../oracles/rate-audit.md)
- Enables [When does a first-slot wait save attempts?](../../anchors/spare.md)
- Enables [One spare on a graph](spare-circuits.md)
- Enables [A finite price certificate for hidden redraws](../sea/spare-drift.md)
- Enables [What a relay test costs when only one label can be spared](spare-count.md)
- Enables [Two sources at five quarters, with the flag after slot one](spare-demo.md)
- Enables [When do fair but correlated exits cost less than three attempts?](spare-corr.md)
- Enables [A finite upper bound from the first slot that reveals a redraw](../sea/multi-drift.md)
- Enables [The value of a third automatic retry on a shared clock](multi-twin.md)
- Enables [A joint advantage before one mean redraw interval on any matching graph](multi-cross.md)
- Enables [When to try the fourth relay](multi-four.md)
- Enables [A convergent finite optimization for arbitrary queue histories](multi-limit.md)
- Enables [Two counts price every complete matching graph](multi-uniform.md)
- Enables [A strict gap after a silent redraw on three correlated relays](return-gap.md)
- Enables [How much can perfect change notifications save on an arbitrary graph?](return-flag.md)
- Enables [A return theorem through rank five for fair exits](return-rank.md)
- Enables [Replaying a schedule from different buffer states](../sea/age-store.md)
- Enables [When do link ages combine along a route?](age-series.md)
- Enables [What a live mask saves over queues](age-mask.md)
- [Research index](../../INDEX.md)

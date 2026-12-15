---
id: "proof-aged-graph"
title: "A graph scaling law for stale reports"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-matching-held", "proof-matching-queue", "proof-slow-limit"]
enables: ["causeway-rate", "proof-joint-graph", "oracle-rate-audit", "proof-spare-held", "proof-spare-plateau", "proof-spare-joint", "proof-multi-cross", "proof-multi-mixed"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/AgedGraph.lean", "theorems": ["Routing.AgedGraph.splitMass", "Routing.AgedGraph.silent", "Routing.AgedGraph.changedReturn", "Routing.AgedGraph.partition", "Routing.AgedGraph.matchingValue", "Routing.AgedGraph.complement", "Routing.AgedGraph.ceiling", "Routing.AgedGraph.history", "Routing.AgedGraph.simultaneous", "Routing.AgedGraph.optimum", "Routing.AgedGraph.rejection", "Routing.AgedGraph.premium"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/aged_graph.py", "command": "python scripts/experiments/aged_graph.py", "last_exit_code": 0}]}
extension_hooks: ["H64"]
---

# A graph scaling law for stale reports

Let $m$ be the size of a maximum source-to-relay matching,
$X$ the live relays at a fresh draw and $M(X)$ the largest
matching into those relays. Use [held matchings](matching-held.md)
with idle permitted, positive integer report ages and stationary
monitoring. The controller sees dated bits, its own commands and
independent random bits. **It receives no service or queue feedback.**
Keep each age fixed within a run.
Use $b\ge2$ slots per epoch, one possible setup slot, and one final
recovery. Write $p=1-r$ for the probability of copying the mask.
Take $r\to0$, $Er\to\infty$ with graph and hold length fixed.

**For a common marginal $s$ and common age $a$ with
$ar\to\alpha\in[0,\infty]$, the maximum mean deliveries per slot
converge to**
$$
 \boxed{sm+e^{-\alpha}(\mathbb E M(X)-sm).} \tag{1}
$$
Thus the gain in throughput from observing which relays are live
halves for every additional $\log 2$ units of scaled delay. In
epochs the half-life is asymptotic to $\log(2)/r$. Correlation of
the exits at a draw is arbitrary. This clock differs from the
[near-tie loss calculation](slow-limit.md), where the **total**
expected number of changes stays bounded.

**There is also a price for stale information.** Suppose $0<s<1$
and even the **youngest** report has age $a$ as above. At every
positive limiting delivery rate, every held policy has limiting
inferior attempts per delivery at least
$$
 \boxed{1+\frac1s+\frac{1-\beta}{\beta}},\qquad
 \beta=s+(1-s)e^{-\alpha}. \tag{2}
$$
For independent bits and every fixed total floor in $(0,sm)$
[queue-only waiting](matching-queue.md) costs $1+1/s$ in the limit.
Thus every $\alpha>0$ forces a strict disadvantage for even the best
held algorithm at these floors. At $\alpha=\infty$ (2) is sharp
at positive rates through $sm$ as a limiting rate. At $\alpha=0$ the bound is sharp
through the full capacity if **all** report ages times $r$ vanish.
The exact attempt cost at intermediate delays is open.

## The capacity formula with mixed ages

At a given date let $\pi_j$ be the conditional probability that
relay $j$ works, given **all** available reports. For nonnegative
source weights $w_i$, the optimal weighted deliveries per slot equal
$$
 \mathbb E\max_{D\text{ matching}}\sum_{ij\in D} w_i\pi_j
 +O_w(r+1/E). \tag{3}
$$
This holds uniformly in the ages and for any joint draw law.
Allowing matchings to omit sources makes these support values
characterize the whole limiting downward closed region by separation.
Equivalently one may take the averaged convex hull of vectors with
entry $\pi_j$ at each matched source and zero elsewhere. For each
such vector, sample a table of matchings once at startup using the desired
distribution for each possible posterior vector.

For the upper bound, blocked exits take at most one packet per
relay per constant stretch. All other admissions are bounded by the
edge count into working relays under the chosen matching. Conditional
expectation gives (3) as an upper bound up to $O_w(r+1/E)$.
Commands cannot influence the report process. Given the full report
history, a route chosen from it using independent private randomness
supplies no additional current information.

For the lower bound use a fixed maximizing matching for each
posterior. The calculation below shows that the vector is determined
by the oldest complete mask, the terminal restrictions at the report
dates and the indicators of no visible change in each intervening
gap. When the epoch advances one step, these summaries stay the same
unless there is a redraw at one of the **new report dates**.
In fact, each sliding gap drops its first transition and adds one
at the other end. If neither changes the mask, the no-change
indicator for that gap is unchanged. The last gap observes nothing.
A union bound over distinct dates therefore gives probability at most
$dr$ of changing commands. A live relay inherits a resident only on
a redraw. Away from these two events and startup, every selected
live relay gets $b$ admissions. This proves the uniform error in
(3), including for an initial random table.

With a common age $a$, the full observed mask $X$ at that date is
sufficient. Its posterior is $(1-p^a)s+p^a\mathbf1_{j\in X}$.
A matching maximizing the live count can be augmented to size $m$
while keeping every covered relay, since an augmenting path leaves
every interior vertex matched. The two terms are therefore
simultaneously maximized, proving (1). In this case use a fixed
maximizer for each dated mask every epoch. The expected fraction
of changes is at most $r$, and a live exit can inherit a resident
only on a redraw. This again gives finite error $O(r+1/E)$
about the formula with $p^a$ in place of $e^{-\alpha}$.

To prove (2), conditional on the available reports a chosen relay
works with probability at most $\beta_E=s+(1-s)p^a$. The same holds
conditional on the entire mask history up to the youngest report.
First-hop attempts in an epoch are fixed by commands and setup
before unreported outcomes are seen. With $y$ admissions per slot
and $l$ rejections per slot in expectation, the live admissions obey
$$
 y-d(r+1/E)\le\beta_E(y+l),
$$
where $d$ is the number of relays. Insert the resulting rejection
bound in [the occupancy inequality](matching-held.md). For
$\alpha=\infty$ use a fixed maximum matching forever. Each matched
lane receives a first hop every slot after setup. Its post-slot
occupancy is exactly the failure indicator. It therefore delivers
at rate $s$ and costs two attempts per slot in the limit, including
rejections. This gives $2/s$, equal to (2) there.

## Computing the posterior without a growing history

The following finite experiment computes (3). Its number of stages
depends on the **number of distinct ages**, even when the oldest
measurement is arbitrarily old. It also computes the limit when
each age times $r$ converges.

Start with a full draw at the oldest available date. All bits at
that date are known. Advance to the next more recent report date
and finally to the present. In each gap of $n$ epochs, let $O$
be the bits still being observed throughout those $n$ updates.
The sets shrink. At the start the current restriction $x$ on $O$
is known. Write $\mu_O$ for the marginal law and $v(z)$ for the
vector of fresh live probabilities conditional on that restriction
being $z$. Retain the vector $\pi$ of current conditional means.

* The terminal restriction $z$ has probability
  $p^n\mathbf1_{z=x}+(1-p^n)\mu_O(z)$.
* A subevent of $z=x$ is that **no visible change** occurred. Its
  mass is $h=(p+r\mu_O(x))^n$. On that event replace $\pi$ by
  $(p^n/h)\pi+(1-p^n/h)v(x)$.
* On all remaining branches replace $\pi$ by $v(z)$. Discard
  branches of zero mass. Then shrink $O$ for the next gap.

A visible change proves that a redraw occurred. Conditional on the
last redraw and its observed restriction, the unobserved bits have
the conditional fresh law. Later copied observations give no
further information, and any invisible redraw with the same
restriction regenerates that same law. If there was no visible
change, the alternative is no redraw at all, of unconditional
mass $p^n$. These facts prove the updates even if the controller
retains every individual bit and its date.

For $nr\to u$ replace $p^n,h$ by $e^{-u}$ and
$e^{-u(1-\mu_O(x))}$. At $u=\infty$ retain $h=1$ for a deterministic
restriction and zero otherwise. Zero-length gaps do nothing.
Zero-mass branches have bounded value and can be discarded in
the limit. If several scaled ages diverge, the gap down to the
largest finite scaled age is itself divergent. Across that gap
the older history is erased in distribution. Indeed each terminal
restriction has its fresh mass, and the no-redraw probability
vanishes. This also covers a final gap observing nothing. Thus
the limiting experiment is unambiguous even with ties and several
unbounded ages.

## When one slow report costs nothing

For two sources connected to all three relays let the slow age
be $d_E$ with $rd_E\to u$, and put $z=e^{-u}$. At maximum aggregate
rate the two laws below give the following **deliveries per slot**.

| Ages | Three independent fair bits | Weights 1 on empty/full and 5 otherwise |
|---|---:|---:|
| $(1,1,d_E)$ | $11/8$ | $47/32$ |
| $(1,d_E,d_E)$ | $5/4+z/8$ | $21/16+5z/32$ |
| $(d_E,d_E,d_E)$ | $1+3z/8$ | $1+15z/32$ |

With two fast reports, take both fast lanes if they work. Otherwise
take the third and the best fast lane. This already achieves full
information throughput. With one fast report, call its bit A and
the others B,C. If A fails take B,C. If A works take A and the
higher conditional mean. By symmetry this gives
$$
 3/2-\Pr(A=B=1)+
 \tfrac12\mathbb E[\mathbf1_A|\pi_B-\pi_C|].
$$
Any visible change erases the difference by exchangeability. On
the no-change branch its multiplier cancels the branch mass and
leaves $z\Pr(A=1,B\ne C)$ for the last expectation. The equal-age
row follows from (1).

The [calculator](../../scripts/experiments/aged_graph.py) compares
the posterior law with full enumeration of 8,184 dated histories
in 72 finite tests, including a law with impossible masks. It checks
216 matching support values and the limiting table at two decimal
precisions. The displayed closed forms follow from the argument
above.

## Formal scope

[AgedGraph.lean](../../lean/Sea/AgedGraph.lean) clears denominators
using copy and redraw weights $P,R$. For an interval with fixed
visible coordinates, let $Q\le R$ be the redraw weight preserving
the observed values. Theorems `silent`, `changedReturn` and
`partition` verify the posterior mixture on an unchanged word, the
nonnegative mass of a change followed by a return, and the total
mass split. With $Q=R$, `matchingValue` and `optimum` give the
equal-age value assuming a maximum live matching and an augmentation
step preserving its live count. The graph argument supplies that
step. Theorem `history` sums the live-hop bound over weighted
histories. Given the blocked-admission and packet cost bounds,
`rejection` and `premium` derive the extra rejection charge and the
combined coefficient $1/s+1/\beta$ with both error terms retained.

## Connected nodes

- Uses [The full cost and delivery boundary for a held matching on any bipartite graph](matching-held.md)
- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Uses [A limiting crossing with two fast reports and one slow report](slow-limit.md)
- Enables [The price of a delivery guarantee](../../causeways/rate.md)
- Enables [One spare relay gives simultaneous improvements at large report ages](joint-graph.md)
- Enables [Replaying the delivery-floor and graph results](../oracles/rate-audit.md)
- Enables [A short reservation gives the exact price crossing for one spare relay](spare-held.md)
- Enables [At a finite report age, stale information stops saving transmissions](spare-plateau.md)
- Enables [When one queue policy beats every eligible held policy on both measures](spare-joint.md)
- Enables [A joint advantage before one mean redraw interval on any matching graph](multi-cross.md)
- Enables [Which delays actually cost throughput?](multi-mixed.md)
- [Research index](../../INDEX.md)

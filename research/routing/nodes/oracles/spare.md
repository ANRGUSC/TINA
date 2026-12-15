---
id: "oracle-spare"
title: "A hidden redraw changes the first corner of the one-spare boundary"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-spare", "proof-spare-count", "sea-spare-drift"]
enables: ["friction-spare", "proof-spare-frontier", "causeway-spare", "oracle-spare-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/spare_oracle.py", "command": "python scripts/experiments/spare_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# A hidden redraw changes the first corner of the one-spare boundary

At ten slots with two sources and three independent fair exits,
**revealing each redraw after slot one saves $1/1820$ attempt per
slot at $y=6/5$**. Both senders have exactly the same matching menu.
On the first slot they make their choices with exactly the same
access to the current flag. The difference is whether they can use
that flag to decide when to stop searching.

Use the [matching queue](../proofs/matching-queue.md) with no setup,
$m$ sources, $d=m+1$ labels and success probability $s$. Write $y,t$
for expected deliveries and attempts per slot, $f=t-2y$. Take fixed
$b$ slots per epoch, $r\to0$ and $Er\to\infty$. The
[exact calculator](../../scripts/experiments/spare_oracle.py)
tests one whole epoch at a time against every causal decision tree.
The following pairs give the lower boundary from $ms$ to capacity
for $m=2$, $s=1/2$, $b=10$. Interpolate neighboring pairs with
one private coin.

| Policy | Queue observations $(y,f)$ | With flags after slot one $(y,f)$ |
|---|---:|---:|
| Fixed pair | $(1,1)$ | $(1,1)$ |
| Search after one failure | $(475/384,83/64)$ | $(6/5,5/4)$ |
| Search after one or two failures | $(839/640,89/64)$ | $(839/640,89/64)$ |
| Full search | $(11/8,83/56)$ | $(11/8,83/56)$ |

The slopes of $f$ against $y$ are $114/91,90/71,10/7$. With the
announcement only the first changes, to $5/4$. At $y=5/4$ both
prices agree. The queue sender chooses the second search rule
with probability $25/142$ and the first otherwise, giving
$t/y=1083/355$. The deviation that waits only with one resident
gives $(43/32,23/16)$, on the last segment. Its saving over
interpolation between the two outer endpoints is $1/224$ per slot.
At nine slots the whole boundary has slope $9/7$ in $f$.

## Why the two search rules need memory

Remember a set of $m$ or $d$ tested labels, beginning with a fixed
$m$. All residents retry. If there are $d$ residents they test all
labels automatically. Otherwise test $m$ remembered labels, including
every resident. If there is a choice, omit the first vacant one.
After $1$ through $k$ failures on this opener, add the remaining
label in slot two. Keep every tested working label busy up to the
matching limit. After testing $d$ with no failures, remember just
$m$ of them. Full search instead tests all $d$ immediately whenever
there is a resident and adds the spare after any failure on an
$m$-test opener.

There is one extra instruction for a cutoff $k$. If all $d$ were
remembered and the opening queue vector is unchanged, test the
omitted label too. With a flag the sender can restrict this extra
instruction to copies. For example, suppose A and B are full and C
worked. On a copy, waiting on C at the opener and leaving C idle
again would waste service. On a redraw where A and B both fail,
the queues after the opener look identical. The queue sender
cannot reserve the return to C for the copy alone.

The script checks the policy from empty queues and from every
compatible labelled start against every fresh mask and a following
copy. The first epoch settles the remembered set and queues. A copy
preserves them. Let $P$ be the fresh transition on these settled
states and $g$ the per-slot reward on a copy, separately for admissions
and failures. The computed constants $a$ and vectors $v$ satisfy
$a+v=g+Pv$. For transitions $(1-r)I+rP$, summing the corresponding
identity with $v/r$ gives mean reward $a+O(1/(Er))$.
The bounded startup and redraw rewards add $O(1/E+r)$.
The packet check counts an entering resident separately and drains
each final resident once.

## An independent test of every competing tree

For analysis, condition on the seed, history and flags **through
the preceding epoch**. Keep the identities of tested failures and
tested successes since the last draw. Their counts are $(i,j)$.
Untested bits on a copy are still independent with the original
law. A fictitious independent flag at the empty initial state makes
both branches sample exactly the required fresh mask.

For each pair of neighboring policies take their slope $\lambda$
and let $G=\lambda y-f$ at the right endpoint. Form $V$ by
combining that policy's admission and failure vectors with weights
$\lambda,-1$. To define the vectors also at intermediate states,
the linear equations allow single tests of unmarked bits at zero
elapsed time until $m$ are tested, then a final such test when
the cutoff applies. These equations only propose a potential.
The test of its validity uses actual timed actions. Put
$$
 U(i,j)=\big(\max V-\min V+\lambda m+|G|+1\big)(d-i-j).
$$
For one epoch let $A$ count admissions, $F$ failed exits and $J$
rejected first hops. Primes denote the end of the epoch. Form
$$
 R(r)=\mathbb E\left[V'-V+r\left(U'-U+
            \frac{\lambda A-F-J}{b}-G\right)\right].
$$
This polynomial has degree at most two. The script maximizes
its constant and linear coefficients in lexicographic order.
The largest pair over all starting states and trees equals $(0,0)$
at each tested support. Every tree therefore satisfies
$R(r)\le O(r^2)$ uniformly as $r\to0$, since the menu of deterministic
trees and starting states is finite. Summing and dividing by $Er$
gives $\lambda y-f\le G+O(r+1/(Er))$. Total admissions count all
deliveries including recovery. Independent randomization preserves
this bound. Splitting copy and fresh histories after the opener
breaks the first queue certificate at $(i,j)=(2,1)$, where the
maximum becomes $(0,1/455)$.

The recursion keeps the whole tested subset and the observed
occupied subset within the epoch. A path's weight on a fresh
mask is the product of the probabilities of the tested bits. On a
copy, give incompatible observations weight zero and multiply only
over previously untested bits. Sum these weighted continuations
before maximizing whenever the queue observation is the same.
The calculation retains empty, partial and rejected first hops.
Without setup, assignments to the same relay set have identical
total rewards and possible continuations. The 13 matchings on
$K_{2,3}$ and eight on neighborhoods $AB,BC$ give exactly the same
seven sets. Neighborhoods $A,BC$ lose the pair $BC$.

## Replay

Run `python3 scripts/experiments/spare_oracle.py` from the routing
directory. The queue-only checks cover **36 supports in 17 cases**,
with 182,051 cached decision states and 21,520 fresh-mask and copy
replays. The announced-flag comparison is additional. The calculator
uses integer masses and rational prices throughout.

| $m$ | $s$ | Epoch lengths |
|---:|---:|---|
| 1 | $1/2$ | 2, 5, 6 |
| 2 | $1/2$ | 2, 3, 8, 9, 10, 21 |
| 2 | $1/4$ | 65, 66 |
| 2 | $2/3$ | 4, 5 |
| 3 | $1/2$ | 17, 18 |
| 3 | $3/4$ | 5 |
| 4 | $9/10$ | 3 |

At $m=3,s=1/2,b=18$ the first two slopes are
$21318/18949$ and $1446/1285$. Replacing them by a single
$q/(s-1/b)=9/8$ with $q=1-s$ misses the cost of returning after
unchanged observations. These are checks for the listed parameters.

## Observing other exits on the same clock

Three additional checks price the circuit when one or two other
relays can operate alongside any circuit matching. Test each extra
relay every slot, admitting a packet whenever vacant. Its occupancy
after slot one reveals its bit. For an upper bound on circuit reward,
supply these bits then even to policies that skipped those tests.
The potential now includes the full vector of extra bits. A fresh
vector equal to the previous one stays grouped with the copy.
A different vector gets its own continuation. For startup one may
sample a fictitious previous vector with the stationary law
independently of the untested circuit.

The reported pairs exclude the extra relays. Each contributes
$(s,1-s)$ in the limit. This is optimal at all tested slopes
$\lambda>(1-s)/s$. The marked-test identity applied to the relay
alone gives $f\ge (1-s)y/s-o(1)$ and its rate cannot exceed $s$
in the limit. Both bounds hold with the actual queue observations
and become equalities under continuous testing.

With two competing sources, fair bits and ten slots, one extra
relay changes the first circuit slope to $1130/903$. At $s=2/3$
and five slots the script certifies four segments with one extra
relay and five with two. The cutoff vector is indexed by the
number of live extra relays seen after the opener. The first
nontrivial cutoff with two extras is $(1,0,0)$. The three checks
add 12 supports, 92,332 decision states and 15,648 paired replays.

## Connected nodes

- Uses [When does a first-slot wait save attempts?](../../anchors/spare.md)
- Uses [What a relay test costs when only one label can be spared](../proofs/spare-count.md)
- Uses [A finite price certificate for hidden redraws](../sea/spare-drift.md)
- Enables [What does a redraw announcement buy after the first slot?](../friction/spare.md)
- Enables [Exact delivery and transmission cost on a circuit with one spare relay](../proofs/spare-frontier.md)
- Enables [Why the best use of a spare relay changes at ten slots](../../causeways/spare.md)
- Enables [Independent replay of the waiting rules and price thresholds](spare-audit.md)
- [Research index](../../INDEX.md)

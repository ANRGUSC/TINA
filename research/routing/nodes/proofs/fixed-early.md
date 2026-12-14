---
id: "proof-fixed-early"
title: "A single queue policy wins through 85 percent copying"
state: "S4"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-epoch", "proof-queue-epochs", "proof-efficiency"]
enables: ["proof-sharp-fixed"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/FixedRate.lean", "theorems": ["Routing.FixedRate.quadratic"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/fixed_early.py", "command": "python scripts/experiments/fixed_early.py", "last_exit_code": 0}]}
extension_hooks: []
---

# A single queue policy wins through 85 percent copying

**If $p\le17/20$ and $E\ge106000$, one queue-only rule delivers more
and spends fewer attempts per delivery than every held program.** This
covers every expected delivery floor feasible for a held program.
The held sender may even see all queues and all masks through the preceding
epoch before choosing its three-slot hold. It has no information about
the current innovation.

Use the [three-relay model](../direct/relay-hold.md) with $r=1-p$.
Write $y,t$ for the mean delivered and mean data attempts, including
a single final recovery. The policy uses [recency](queue-epochs.md)
with one change. **If all queues are full, install the first different
lane in the priority order.** The offer is lost either way. A change
avoids a rejected first hop. If any queue is empty, stay at an empty
installation or switch to the first empty lane. After admission and
before service move occupied lanes to the front, preserving order
within each group.

| Copy interval | Sufficient epochs | Rule |
|---|---:|---|
| $[0,1/2]$ | 32 | [Original recency](efficiency.md) |
| $[0,4/5]$ | 2,000 | Switch when all full |
| $[0,17/20]$ | 106,000 | Switch when all full |

The numbers are sufficient bounds. They come from controlling the
worst terminal state. There is no claim of a crossing at $17/20$.

## Delivery comparison

Let $b$ indicate that the just-installed lane is blocked after an
epoch. Replaying the rule shows that the next epoch's losses plus
the new $b$ are at most $b+3\mathbf1_{x=0}$ on a copy of mask $x$.
On a redraw the conditional mean is at most $b+22/32$. The latter
bound uses only whether the installed relay is full, which implies
it is blocked. The [calculator](../../scripts/experiments/fixed_early.py)
checks both inequalities directly for all 192 triples of incoming
queues, installation and current mask. The initial average is at most
$22/32$. Stationarity gives the resulting loss bound
$$
 32(3E-y_{\rm queue})\le22+(E-1)(3+19r).
$$
A held command loses at least two offers on a blocked lane. Its
unconditional probability of choosing one is at least
$p/32+r/2$, from copying a dead mask or redrawing a blocked exit.
So $32(y_{\rm queue}-y_{\rm held})\ge(11r-1)E-19p$.
This is positive throughout the stated ranges for the modified rule.

## Certifying the pooled ratios on whole intervals

For each sender use the 81 states $(q,i,z)$ of the
[attempt calculation](efficiency.md). Here $q$ is occupied,
$i$ installed and $z$ the previous live mask, with $q\cap z=\varnothing$.
For the queue sender the labels are current priority ranks.
The previous mask is used for evaluating transitions only. For
the held sender the lanes retain their names. Let $P_p$ denote
the expectation of a one-epoch outcome under the row's command
and the copy-or-redraw transition. In both models $P_p$ is affine
in $p$ for each fixed state and command.

At each knot $p_i$ use price $a_i$ from this table. Entries in
both rows are integers.

| $1000p_i$ | 0 | 125 | 250 | 375 | 500 | 625 | 700 | 750 | 800 | 850 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $10000a_i$ | 35000 | 34750 | 34500 | 33800 | 33200 | 32500 | 32150 | 31950 | 31700 | 31498 |

Set $c_i=T-a_iY$ for the held sender and $c_i=a_iY-T$ for the
queue sender. The [slot ledger](../sea/epoch.md) uses admissions for
$Y$ and prepays the successful final hop in $T$. Generate a potential
$V_i$ by 128 iterations from zero of
$$
 v(s)\mapsto\min_k P_{p_i}[c_i+v(s')\mid s,k].
$$
The queue sender has just one choice. No convergence assumption on the
iterations is needed. For each knot set $H_i=(1-p_i)V_i$ and
$C_i=(1-p_i)c_i$. For $p=(1-x)p_i+xp_j$ between consecutive knots
interpolate $H,C$ with weights $1-x,x$. Both senders now use the same
price
$$
 \frac{(1-x)(1-p_i)a_i+x(1-p_j)a_j}{1-p}.
$$

For a fixed state and command the drift $P_p[C+H(s')]-H(s)$ is a
quadratic with weights $(1-x)^2,x(1-x),x^2$. Define
$$
 D_{ij}=P_{p_j}[C_i+H_i(s')]-H_i(s).
$$
The three coefficients are $D_{ii},D_{ij}+D_{ji},D_{jj}$. At each
state the calculator takes the minimum over commands separately for
each $D$. Even this relaxation gives a positive lower bound. For each
sender and interval let $g$ be the smallest of the first, half the
middle and the last bounds over all states. Let $B$ be the larger
endpoint span of $H_i,H_j$. Integer comparisons give $g>1/6000$
and $B<19$ everywhere. The [quadratic inequality](../../lean/Sea/FixedRate.lean)
verifies the cross-term step after clearing denominators.

Summing conditional drifts gives expected total score at least
$Eg-B$ for either sender, even when the held choice depends on
the entire past. Thus for $E>B/g$ their pooled ratios straddle
the interpolated price strictly. Both deliver from the first epoch.
The largest sufficient integer $\lfloor B/g\rfloor+1$ among the
first eight intervals is 1,861. On $[4/5,17/20]$ the integers are
105,477 for the held sender and 78,687 for the queue sender. The
rounded bounds above use these interval-specific checks.

## Connected nodes

- Uses [What one held relay command costs](../sea/epoch.md)
- Uses [When remembering the last exit test is optimal](queue-epochs.md)
- Uses [More deliveries with fewer attempts per delivery](efficiency.md)
- Enables [One unresolved lane gives the sharp queue price above half rate](sharp-fixed.md)
- [Research index](../../INDEX.md)

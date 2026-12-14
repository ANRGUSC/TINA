---
id: "proof-efficiency"
title: "More deliveries with fewer attempts per delivery"
state: "S7"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-pooled-floor", "proof-segments", "sea-epoch"]
enables: ["causeway-epochs", "proof-epoch-compare", "sea-rare-residual", "proof-fixed-early", "proof-fixed-rate"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/TailDrops.lean", "theorems": ["Routing.TailDrops.only_full", "Routing.TailDrops.local_bound", "Routing.TailDrops.path_upper", "Routing.TailDrops.held_bound", "Routing.TailDrops.split", "Routing.TailDrops.dead_weight", "Routing.TailDrops.other_weight", "Routing.TailDrops.strict"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/BellmanDrift.lean", "theorems": ["Routing.BellmanDrift.score_bound", "Routing.BellmanDrift.Kernel.step", "Routing.BellmanDrift.Kernel.successive", "Routing.BellmanDrift.Kernel.propagate", "Routing.BellmanDrift.Kernel.initial"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/efficiency_epochs.py", "command": "python scripts/experiments/efficiency_epochs.py", "last_exit_code": 0}]}
extension_hooks: []
---

# More deliveries with fewer attempts per delivery

**One queue-only policy beats every three-slot held policy on three
measures at once.** It delivers more packets in expectation, spends
fewer pooled data attempts per delivery and has fewer mean relay
rejections. This holds throughout either of the following ranges.

| Mask copy probability $p$ | Number of traffic epochs $E$ |
|---|---:|
| $[0,1/4]$ | Every $E\ge1$ |
| $[0,1/2]$ | Every $E\ge32$ |

The policy is the [recency rule](queue-epochs.md). Stay when the installed
relay is empty or all are full. Otherwise switch to the first empty relay
in a priority list starting A, B, C. After admission promote every
occupied relay to the front, preserving order within the two groups.
The rule also minimizes expected total drops in these ranges whenever
$p\ge(131-16\sqrt{67})/3$. The [unconstrained queue optimum](floor.md)
for pooled cost is a separate question.

Use the [original three-relay experiment](../direct/relay-hold.md),
initially empty with A installed. Masks remain fixed for three slots.
Each boundary copies with probability $p$ and redraws with probability
$r=1-p$ from the stationary law $\mu=w/32$, where
$w=(1,5,5,5,5,5,5,1)$ in mask order. A one bit means live.
Recovery runs once after all $3E$ offers. Even a held controller
given the **entire previous mask, all older masks and the true queues**
before each epoch satisfies the bounds. There is no current innovation
information before its decision. This includes the original three
delayed reports and any other strictly positive report ages.

## Separate charges

Switching consumes one offer and uses no first-hop attempt. Staying
sends one offer, rejected if the installed relay is full. Every occupied
relay then tries its exit, including during setup. Let $S$ count setup
losses, $R$ count relay rejections and $F$ count failed exit attempts.
For deliveries $Y$ and data attempts $T$,

$$
 Y=3E-S-R,\qquad T=2Y+R+F,\qquad
 P=\frac{\mathbb E T}{\mathbb E Y}.
$$

We can charge both successful hops at admission, including for a packet
eventually delivered in recovery. During any epoch this accounting
equals actual attempts plus the change in the number of residents.
The correction telescopes. Charging future service leaves the residents
and their retries in place. Recency and every held policy admit a packet in the first
epoch, so the pooled denominators are positive.

The [loss comparison](segments.md) gives the strict delivery inequality.
Here is a shorter application of its recency estimate. A held choice
is bad with probability at least $(1+15r)/32$ from all-dead current
masks and nonempty redraws with the chosen exit bad. A bad choice
costs at least two offers. For recency, add the change in the indicator
that the installed exit is bad. Expected adjusted drops cost at most
$22/32$ initially and at most $(22r+3p)/32$ at each subsequent epoch
by the redraw and copy bounds. The terminal indicator has mean at least
$1/32$. Consequently

$$
32\,\mathbb E[Y_{\rm rec}-Y_{\rm held}]
 \ge (11r-1)E+19r-18>0
 \quad (E\ge2,\ p\le1/2).
$$

At $E=1$ even a controller seeing the current mask loses at least
$17/32$ on average. A bad A on a nonempty mask costs at least one
and a dead mask costs at least two. Recency loses $16/32$.

### Relay rejections alone

A held choice sends at least twice to the same relay. It incurs at
least one rejection on a bad exit. Recency rejects only if all three
queues are full. This requires at least three earlier admissions and
two earlier changes, and the preceding slot must have used the all-dead
mask. That mask has marginal probability $1/32$ in every slot. Hence

$$
 32\,\mathbb E R_{\rm rec}\le\max(0,3E-5),\qquad
 32\,\mathbb E R_{\rm held}\ge E(1+15r).
$$

The strict advantage thus extends at least to $p=13/15$. At $p=1$
and $E\ge3$ it reverses against a feasible held policy. The old reports
reveal the fixed mask. Hold a live lane if possible, otherwise cycle
B, C, A, changing every epoch. On the dead mask the held policy sends
$2E$ times and admits three, so its expected rejections are $(2E-3)/32$.
Recency fills the buffers on slots one, three and five and then rejects
every remaining offer on that mask, for mean $(3E-5)/32$. Neither
policy rejects on a nonempty frozen mask. Setup losses alone also have
no uniform advantage since a held policy can always stay on A.

[TailDrops.lean](../../lean/Sea/TailDrops.lean) derives the necessary preceding outage from the actual local update and checks the rejection charge for a held blocked action. It verifies the two mask weights and compares the bounds even using the weaker $3E-1$ local numerator. The stationary average and the five-slot initial improvement are given above.

## A pooled-cost certificate for unbounded horizons

At a proposed separating ratio $a/b$, give the held action the score
$bT-aY$ and the recency rule the opposite score $aY-bT$. A positive
expected score on each side certifies $P_{\rm rec}<a/b<P_{\rm held}$.
The following rational bounds apply to the two expected scores.

| $p$ | $E$ | $a/b$ | Recency lower bound | Held lower bound |
|---|---:|---:|---:|---:|
| $[0,1/4]$ | 1 | $27/10$ | $1/8$ | $1/8$ |
| $[0,1/4]$ | 2 | $29/10$ | $1/8$ | $1/8$ |
| $[0,1/4]$ | 3 | $31/10$ | $1/8$ | $1/8$ |
| $[0,1/4]$ | 4 or 5 | $16/5$ | $1/8$ | $1/8$ |
| $[0,1/4]$ | $6+n$ | $10/3$ | $7+n/16$ | $3/10+3n/2$ |
| $[1/4,1/2]$ | $32+n$ | $10/3$ | $21+3n/8$ | $2+3n/4$ |

Here $n$ is any nonnegative integer. For example, at every $p\le1/2$
and $E\ge32$, the two margins at $10/3$ are at least
$8+(E-32)/16$ and $2+3(E-32)/4$. Since $\mathbb E Y\le3E$,

$$
 P_{\rm held}-P_{\rm rec}
 \ge\frac{10+13(E-32)/16}{9E}.
$$

The resulting lower limit is at least $13/144$ attempts per delivery.

### How to check the table

A state $s=(q,i,z)$ records the occupied set, installed route and
previous mask. It has $q\cap z=\varnothing$, giving 81 states.
For recency, rename the lanes by current priority at every epoch
boundary, including the corresponding bits of the completed mask.
The law is invariant under these permutations. The recency action
uses only queues and priority. The previous mask is present for
evaluating probabilities. A held action may use all three coordinates.

Fix a subinterval $I=[k/32,(k+1)/32]$. For a held choice $j$ or the
single recency strategy, replay three slots under mask $m$ to obtain
a score $c(s,j,m)$ and successor $s'(s,j,m)$. Define

$$
 (Lv)(s)=\min_{j,\ u\in\partial I}
 \sum_m\left((1-u)\mu(m)+u\,\mathbf1\{m=z\}\right)
 \left(c(s,j,m)+v(s'(s,j,m))\right).
$$

For fixed $j$ the expression is affine in $u$, so the endpoints suffice.
Allowing a new minimizing choice of $u$ at every state can only lower
the score for a fixed $p\in I$. Starting from $v_0=0$ and iterating
$v_{h+1}=Lv_h$ therefore bounds all causal choices from below, including
mixtures. Initially average $v_h(\varnothing,\mathrm A,z)$ over
$z\sim\mu$. This gives the held controller the monitoring mask from
epoch $-1$ before the first choice.

[efficiency_epochs.py](../../scripts/experiments/efficiency_epochs.py)
checks the table with integer numerators over $1024^h$ before the initial
average. It cross-checks all 768 epoch transitions against a packet-ID
ledger. For the last two rows it checks the initial average at the
displayed base horizon $h=6$ or $32$, and also verifies
$v_h-v_{h-1}\ge\delta$ **at every state**, with $\delta$ the slope in
the corresponding score column.

[BellmanDrift.lean](../../lean/Sea/BellmanDrift.lean) proves the propagation step for signed integer scores and any nonempty finite choice of rows at each state. Every row must have the same total weight $W$. Here a row fixes a command and a grid endpoint, $W=1024$ and $V_h=W^h v_h$. At the base horizon $H$ the script checks $V_H(s)\ge W V_{H-1}(s)+d$ for every state, with $d=W^H\delta$. Multiplying a continuation bound by a row's nonnegative weights gives the same increment $Wd$ for every candidate. Taking the minimum preserves the bound even when the minimizing row changes.

For every $n\ge0$, `Kernel.propagate` and `Kernel.initial` give

$$
V_{H+n}(s)\ge W^n\bigl(V_H(s)+nd\bigr),\qquad
A_{H+n}\ge W^n\bigl(A_H+32nd\bigr),
$$

where $A_h=\sum_z w(z)V_h(\varnothing,\mathrm A,z)$. Dividing the second inequality by $32W^{H+n}$ gives the stated gain $n\delta$ above the initial mean at $H$. The Lean proof is conditional on the row masses and the statewise drift inequality. The Python script supplies the packet replay, numerical rows, base margins and drift checks at $H=6$ and $H=32$.

## Why the length of the run matters

At $p=1/2$ the pooled comparison goes the other way in two epochs.
For the original ages $(1,2,3)$ choose A if $A_{-1}$ worked and B
otherwise. For the second command take A if $A_0$ worked, then B if
$B_{-1}$ worked, then C as fallback. All three bits arrive in time.
The script sums the 512 triples of masks at epochs $-1,0,1$.

| Rule | Mean setups | Mean rejections | Mean failed exits | Mean deliveries | Pooled attempts |
|---|---:|---:|---:|---:|---:|
| Recency | $957/1024$ | $19/1024$ | $4117/1024$ | $323/64$ | $1809/646$ |
| Held witness | $57/64$ | $993/1024$ | $4703/2048$ | $4239/1024$ | $23645/8478$ |

The held witness spends fewer attempts per delivery and delivers less.
At the same persistence, from 32 epochs onward recency wins both
comparisons against every held rule. The bound 32 is sufficient.

## Connected nodes

- Uses [Five halves is sharp only with at most one delivery](floor.md)
- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Uses [What one held relay command costs](../sea/epoch.md)
- Enables [When does local routing beat the best held route?](../../causeways/epochs.md)
- Enables [For these report ages, the fourth epoch changes the cost ranking](compare.md)
- Enables [From Bellman residuals to a uniform horizon error](../sea/rare-residual.md)
- Enables [A single queue policy wins through 85 percent copying](fixed-early.md)
- Enables [A higher delivery floor can reverse the winner at fixed persistence](fixed-rate.md)
- [Research index](../../INDEX.md)

---
id: "proof-rate-frozen"
title: "Exact attempt costs at every frozen delivery floor"
state: "S7"
track: "direct"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-rate", "proof-segments", "proof-pooled-floor", "sea-epoch"]
enables: ["oracle-rate", "proof-rate-special"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/rate_frozen.py", "command": "python scripts/experiments/rate_frozen.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Exact attempt costs at every frozen delivery floor

When the mask never changes, **the queue sender can attain every useful
cost tradeoff by mixing two schedules**. One admits just the last offer.
The other tests fresh lanes as early as possible and stays after the
first success. The held sender can improve on staying on A when all
exits fail. An immediate switch postpones the first admission by one
slot, saving one rejection and one failed exit.

Use the [three-relay model](segments.md) with $p=1$, $H=3E$,
and any fixed finite report ages. Write $y=\mathbb E Y$,
$t=\mathbb E T$, and require $y\ge d>0$. Recovery counts both the
delivery and its exit attempt. The objective is $t/y$.

## Queue observations

For $H\ge6$ the exact lower boundary of $(y,t)$ is the broken line
through
$$
 (0,0),\qquad (1,5/2),\qquad
 (M,N)=\left(\frac{31H-17}{32},\frac{85H-50}{32}\right).
$$
No policy delivers more than $M$ in expectation. The minimum ratio is
$5/2$ for $0<d\le1$. For $1<d\le M$ it is
$$
 \frac{5/2+(d-1)(2+a_H)}{d},\qquad
 a_H=\frac{23H-32}{31H-49}.
$$
Choose the high-delivery schedule with probability $(d-1)/(M-1)$
before the first offer. At $H=3$ the same description holds with
$(M,N)=(5/2,107/16)$ and $a_H=19/24$.

To realize the first two vertices, switch every slot or switch until
the last slot and then stay. For the third, first stay on A. After
each failure switch to a fresh lane and test it by staying. Keep the
first working lane forever. If all fail, **switch every remaining slot**
to avoid rejections. Every occupied exit still attempts service. For
$H\ge6$ the four cases A, B, C or no first success have weights
$16,10,5,1$ out of 32. They deliver $H,H-1,H-2,3$ at respective costs
$2H,3H-2,4H-6,3H$.

### Why an intermediate test date cannot do better

Fix the private seed. Along the history of repeated failures write
$h_i$ for the slots remaining at the first admission to the $i$th
distinct lane, including that slot. There are $k\le3$ such tests.
They obey $h_1\le H$, $h_i\ge h_{i+1}+2$ and $h_k\ge1$ if $k>0$.
On this history the order may depend on earlier failures, but it is
fixed before any success. Put $W=(16,10,5)$ and $U=(16,6,1)$. These
are the weights of first success at test $i$ and of failure through
test $i$, respectively.

A successful test can account for at most $h_i$ deliveries from then
on. A failed test adds one delivery at recovery and forces $h_i$
failed exits, including setups. Consequently
$$
 32y\le\sum_{i=1}^k(W_i h_i+U_i),\qquad
 32\mathbb E F\ge\sum_{i=1}^k U_i h_i .
$$
Taking the earliest possible tests gives the upper bound $M$.
The [packet ledger](../sea/epoch.md) gives $T=2Y+J+F$, with $J$
rejections. For $a=a_H$, a lower bound on $32[t-(2+a)y]$ is
$$
 \sum_{i=1}^k \big[(U_i-aW_i)h_i-aU_i\big].
$$
At $H\ge6$, $23/31<a\le106/137<19/24$. Tests two and three have
negative coefficients of $h_i$, so for a given $h_1$ include them
whenever they fit and put them at $h_i=h_1-2(i-1)$. The bound now
has just three ranges.

| $h_1$ | Slope | Minimizing $h_1$ |
|---|---:|---:|
| 1 or 2 | $16-16a>0$ | 1 |
| 3 or 4 | $22-26a>0$ | 3 |
| 5 through $H$ | $23-31a<0$ | $H$ |

The value at 3 exceeds that at 1 by $38-48a>0$. Values at 1 and $H$
agree by the definition of $a$. With no tests the bound is zero,
strictly higher. At $H=3$ only the first two ranges occur, and 1 and
3 tie. Averaging the resulting support inequality over seeds proves
the second line segment. The [unconstrained floor](floor.md) proves
the first. The intercept $1/2-a<0$ makes $t/y$ strictly increasing
on the second segment, so any floor above one binds. In fact, for
$1<d<M$ a deterministic policy cannot attain the optimum. Equality
requires a test schedule at either endpoint and equality in both
counting bounds.

## Held reports

The frozen mask is fully known when traffic begins. On every nonempty
mask, staying on a live A or switching once to a working alternative
maximizes deliveries at exactly two attempts per delivery. Replacing
any other behavior by this one can only improve the ratio and
feasibility, since $T-2Y\ge0$ on each trajectory.

Let $k$ count the lanes filled on the all-dead mask. The following
points include the contribution of the nonempty masks. Retain just
$k\le\min(E,3)$.

| $k$ | $32y_k$ | $32t_k$ | Commands when all fail |
|---:|---:|---:|---|
| 1 | $31H-14$ | $64H-31$ | Change to B immediately and keep B |
| 2 | $31H-13$ | $64H-29$ | Change to B immediately, then A in the last epoch |
| 3 | $31H-12$ | $64H-24$ | Change to B immediately, then A and C in the last two epochs |

The slopes from one fill to two and from two to three are 2 and 5.
For $E\ge2$, the **two-fill policy** minimizes the ratio whenever
$d\le y_2$. If $E\ge3$ and $y_2<d\le y_3$, use the three-fill policy
with probability $(d-y_2)/(y_3-y_2)$ and otherwise use two fills.
At $E=1$ only one fill is possible. A floor above the last retained
delivery count is infeasible. Thus for $E\ge3$ maximizing deliveries
first strictly raises the minimum ratio whenever $d<y_3$.

### Cost of a dead mask for any hold length

Let $K\ge2$ be the number of lanes, $L\ge2$ the hold length, and
$H=LE$. A held policy must fill some lane on each dead mask by the
end of the first epoch. For $i=1,\ldots,k$ let $d_i$ be the number
of epochs left, including the epoch that fills lane number $i$ in
order of first use. Then $d_1=E$, $d_i\ge k-i+1$. Use $d_2=0$ when
$k=1$. A lane filled with $d_i$ epochs left incurs at least $Ld_i-1$
failures. The number of setups $S$ is at most $1+d_2$ because after
the first command no change can occur before the second fill. Since
$Y=k$ and $J=H-S-k$,
$$
 T=H-S+k+F\ \ge\ 2H-1+L\sum_{i=2}^k d_i-d_2
 \ \ge\ 2H+L\binom{k}{2}-k .
$$
The first command changes away from A and the last $k-1$ commands
fill distinct fresh lanes, attaining both bounds. This proves the
table and works for any mask law. The probability of each of the
three events A live, only alternatives live, all dead suffices.

## Exchangeable masks and any number of lanes

Here is a finite calculation for every frozen exchangeable law and
$K\ge2$. Let $u_i$ be the probability that $i$ specified lanes all
fail, with $u_0=1$. For a schedule of $k$ tests, replace the weights
above by $W_i=u_{i-1}-u_i$, $U_i=u_i$ and drop the factor 32. Once
a live lane is found, staying on it achieves the largest possible
delivery count with no new failures or rejections. Before then,
alternate lanes in idle slots to avoid rejections. For $K\ge3$
one can reach any distinct target with any positive number of changes
by using a third lane if needed. Exchangeability lets the first test use
whichever lane the initial changes reach. Thus
$$
 y=\sum_{i=1}^k (W_i h_i+u_i),\qquad
 t=2y+\sum_{i=1}^k u_i h_i
$$
is attainable and dominates the original policy in deliveries and
in $t-2y$. The case $k=0$ is the origin.

For $1\le k\le\min(K,\lceil H/2\rceil)$ put
$h_i=1+2(k-i)+x_i$ and $S=H-2k+1$. Then
$S\ge x_1\ge\dots\ge x_k\ge0$. This simplex is the convex hull
of $x_i=S\mathbf1\{i\le j\}$, $0\le j\le k$. For $S>0$ the
weights are successive differences of $1,x_1/S,\ldots,x_k/S,0$.
All vertices are integer schedules, and both counts are affine.
The lower hull of these points therefore suffices for every floor.

With $K=k=2$ there is a parity correction. Write $r=x_1-x_2$.
An odd $r$ leaves an even number of slots to change from the failed
lane to the fresh one. One rejected stay on the failed lane is then
necessary and sufficient, adding $u_1$ to $t$. For each parity of
$r$ in $[0,S]$ take its least and greatest possible value and
$x_2\in\{0,S-r\}$. Interpolating first in $x_2$ and then in $r$
proves sufficiency. With a single lane there is no decision.

## Positive delivery fractions

For fixed $K\ge2$, $L\ge2$ and $0<\rho<1-u_K$, set $d=\rho H$
and send $E$ to infinity. The scaled queue vertices converge to
$$
 (v_j,2v_j+b_j),\qquad
 v_j=1-u_j,\qquad b_j=\sum_{i=1}^j u_i,
 \qquad 0\le j\le K .
$$
The parity correction vanishes. Minimize $2+b/v$ over mixtures of
$(v_j,b_j)$ with $v\ge\rho$. Compactness of the finite mixture
simplex gives the lower limit. For the upper limit mix an optimizer
with an arbitrarily small fraction of the full testing schedule to
obtain strict feasibility, then use the converging finite schedules.
For the held class every retained point converges after scaling to
$(1-u_K,2)$, so its ratio tends to $2/(1-u_K)$. Above $1-u_K$ both
classes are eventually infeasible. At equality, use the finite
counts to test feasibility.

In the three-relay law the limiting queue costs at $j=1,2,3$ exceed
two by $16/16,22/26,23/31$. Hence the least ratio at every fixed
interior floor tends to **$85/31$ for queue observations and $64/31$
for held reports**. Both delivery-maximizing policies have the same
leading costs as their respective ratio optimizers. This agreement
depends on the mask law. With three lanes and equal weights on the
four possible counts of live exits, $u=(1,1/2,1/3,1/4)$.
The first test alone reaches rate $1/2$ at ratio 3, whereas
maximizing the rate $3/4$ costs $2+13/9$ per delivery.

## Reproduction

[rate_frozen.py](../../scripts/experiments/rate_frozen.py) returns
exact hull vertices, schedules and mixing probabilities. Weights
passed to `--counts` are totals by number of live lanes. The default
is `1,15,15,1`. A null optimum means the floor is infeasible.

```sh
python3 scripts/experiments/rate_frozen.py
python3 scripts/experiments/rate_frozen.py --epochs 2 --floor 9/10
python3 scripts/experiments/rate_frozen.py --counts 1,1,1,1 --epochs 100
```

Each run checks the closed forms for $E=2,\ldots,40$. It also
replays every command sequence before the first live test, then
stays on that lane, for sixteen small queue experiments with two
through four lanes. Four separate enumerations check every held
command word on the dead mask. The [history oracle](../oracles/rate.md)
checks short horizons without assuming any frozen-policy structure.

## Connected nodes

- Uses [When can a private coin save attempts?](../../anchors/rate.md)
- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Uses [Five halves is sharp only with at most one delivery](floor.md)
- Uses [What one held relay command costs](../sea/epoch.md)
- Enables [Raising the delivery floor can reverse the cost ranking](../oracles/rate.md)
- Enables [From packet transitions to two optimal private coins](rate-special.md)
- [Research index](../../INDEX.md)

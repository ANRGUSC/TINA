---
id: "oracle-rare"
title: "Finite brackets through 1,600 epochs and a hidden-date test"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-segments", "proof-queue-epochs", "proof-epoch-memory", "proof-equal", "direct-redraw-price"]
enables: ["hybrid-standby", "hybrid-bracket", "hybrid-rare", "oracle-rare-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/rare_oracle.py", "command": "python scripts/experiments/rare_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Finite brackets through 1,600 epochs and a hidden-date test

At report ages $(1,2,3)$ the scaled crossing $c_E=E(1-p_E)$ lies
strictly between $b/10^{20}$ and $(b+1)/10^{20}$ in every row below.
Here $p_E$ is the unique copy probability at which the two optimal
losses agree in the [three-relay model](../proofs/segments.md).

| $E$ | $b$ | Approximate $c_E$ |
|---:|---:|---:|
| 25 | 11630178004711670804 | 0.1163017800 |
| 50 | 11573430896993528026 | 0.1157343090 |
| 100 | 11545186263731870203 | 0.1154518626 |
| 200 | 11531097428734930116 | 0.1153109743 |
| 400 | 11524061541095499552 | 0.1152406154 |
| 800 | 11520545748396882597 | 0.1152054575 |
| 1600 | 11518788392081413148 | 0.1151878839 |

The last two midpoints give $0.1151703103576594$ on extrapolating
linearly in $1/E$. The last five give $0.1151703139663106$ with a
degree-four polynomial. These are numerical checks only. The finite
brackets use integer bounds and do not assume any expansion in $1/E$.

## A lane at a time

[rare_oracle.py](../../scripts/experiments/rare_oracle.py) computes
both values without importing a solver. To predict the held loss at
time $t$, let $z,m,n,x$ be masks at $t-3,t-2,t-1,t$. The sender knows
$z$, $u=m_{AB}$ and $v=n_A$. It remembers the installed lane and three
small numbers $a,b,c$. Write $f_j(y)$ for failure of exit $j$ in mask
$y$. For a compatible completion the pre-offer occupancies are

$$
 q_A=a,\qquad q_B=b f_B(n),\qquad
 q_C=\begin{cases}
 0& c=0,\\
 f_C(n)& c=1,\\
 f_C(m)f_C(n)& c=2 .
 \end{cases}
$$

All numbers start at zero. After choosing $j$ and hearing
$(m_C,n_B,x_A)$, the new $a$ is $f_A(x)$ times the indicator that
A was occupied or selected. The new $b$ indicates B was selected or
$b f_B(n)=1$. The new $c$ is one if C was selected. Otherwise it is
two if $c=1$ or if $c=2$ and $m_C=0$, and zero in every other case.
Indeed a selected relay ends full exactly on failure, and any other
relay remains full only on failure. Thus a lane need only remember
which recent unreported failures would keep its packet. This
construction reaches 490 states including the initial states, agreeing
with the [full completion representation](../proofs/epoch-memory.md).

## Directed bounds

Put $p=P/T$, $S=32T$ and
$K(y,y')=32P\mathbf1_{y=y'}+(T-P)w(y')$ with $w=1$ on masks 0 and
7 and $w=5$ elsewhere. In a held state $s$ let
$M(s)=\sum_{m,n}K(z,m)K(m,n)$ over its compatible completions.
Conditional weights are the summands divided by $M(s)$ since $z$
separates the newer masks from all older data. For a choice $j$, sum
the current drop count with weights $K(z,m)K(m,n)K(n,x)$ to get
$D_j(s)$. For example a stay costs the installed occupancy plus twice
the current failure bit. A change costs $1+f_j(x)(1+q_j)$.

With $B=10^{30}$, initialize $V_0=0$ and make the integer backups

$$
 V_\ell(s)=
 \left\lfloor\frac1S\min_j\left(
 B D_j(s)+\sum_{m_C,n_B,x_A} K(z,m)V_{\ell-1}(s')
 \right)\right\rfloor .
$$

The state $s'$ depends on the choice and the new report. Its factor
$M(s')$ already sums over the remaining hidden bits of $n,x$. Hence
the actual conditional branch probabilities are
$K(z,m)M(s')/(S M(s))$. The decoded value $V_\ell(s)/(B M(s))$
is a lower bound, with error at most $\ell/B$. A minimum of conditional
expectations preserves the previous uniform error and each floor adds
less than $1/(B M(s))\le1/B$. At startup use masses
$w(z)M(s)/(32S^2)$.

On the queue side the script replays [recency](../proofs/queue-epochs.md)
slot by slot, renaming lanes into the new order at each boundary.
Permutation symmetry preserves the kernel. It floors the ordinary
conditional backup at scale $B$, giving the same one-sided error.
Both rounded values are low, so the difference errs by at most $E/B$.
At each lower endpoint the computed held minus queue difference lies
below $-E/B$, and at the upper endpoint it exceeds $E/B$. The script
also checks the gaps at $E=3,4$ and $p=1-1/(8E)$ against exact fractions.
For each $4\le E<40$, the same directed bounds at $1/8$ and
$0.11517\pm0.05/E$ certify both $c_E<1/8$ and
$|c_E-0.11517|<0.05/E$.

## A recovery that costs more when its date is hidden

Start on a long dead run with all queues full. Consider one isolated
redraw with no later changes. Subtract three drops per dead epoch.
The dead redraw itself has residual zero. On a nonempty redraw the
first command costs one on a live lane, three on a failed lane. All
live queues then clear and all failed queues remain full. Later
commands cost zero for staying live, one for changing to a live lane
and three on a bad lane.

For a candidate redraw date take the three commands $a,b,c$ the
sender would use starting there along the unchanged dead history.
Up to the first live report these commands are forced by that history.
The first live report is A, B or C after one, two or three epochs.
At that report it is optimal to take the revealed live lane and stay.
If the installed lane differs, it is either known bad or has conditional
failure probability at least $1/2$. Staying then costs at least $3/2$
in expectation while changing to the known live exit costs one.

Let $w(abc)$ be 32 times mean residual cost until recovery. Enumerating
all 27 words gives a minimum $w(ABC)=91$. Its nonempty draws cost
one on mass $16/32$, four on mass $10/32$ and seven on mass $5/32$.
This word can be aligned with an announced redraw date. A hidden date
requires overlapping triples. For every word the script checks

$$
 w(abc)\ge102+h(ab)-h(bc),\qquad
 h(AB)=-11,\quad h(AC)=-6,\quad h(BB)=-5
$$

with all other values zero. Summing over $N$ consecutive candidate
dates gives an average numerator at least $102-11/N$. The constant
words AAA, BBB and CCC cost 136, 112 and 102. Holding C therefore
attains the optimal limiting mean $102/32$ for a uniformly hidden
date. Randomization preserves the lower bound by conditioning on the
seed. This test prices only the recovery, with no subsequent draws.
The [equal-age calculation](../proofs/equal.md) separately shows why
even a correctly priced first redraw cannot always be multiplied by
the expected number of draws.

## Connected nodes

- Uses [One crossing at every horizon of at least two epochs](../proofs/segments.md)
- Uses [When remembering the last exit test is optimal](../proofs/queue-epochs.md)
- Uses [A finite controller can need arbitrarily old reports](../proofs/epoch-memory.md)
- Uses [Four occupancy counts when all report ages agree](../proofs/equal.md)
- Uses [The cost of the first redraw repeats unchanged](../direct/redraw-price.md)
- Enables [Why waiting on C minimizes the mean cost of leaving a dead mask](../hybrid/standby.md)
- Enables [A certified interval for the scaled crossing](../hybrid/bracket.md)
- Enables [A finite error bound from all 1,470 action comparisons](../hybrid/rare.md)
- Enables [Independent replay and proof boundaries for the fifth cycle](rare-audit.md)
- [Research index](../../INDEX.md)

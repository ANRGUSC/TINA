---
id: "proof-equal"
title: "Four occupancy counts when all report ages agree"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-segments", "proof-queue-epochs", "anchor-rare"]
enables: ["direct-redraw-price", "oracle-rare", "proof-growing", "proof-rare-law", "proof-slow-limit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/rare_oracle.py", "command": "python scripts/experiments/rare_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Four occupancy counts when all report ages agree

When all three exit bits arrive at the same fixed positive age $d$,
**four occupancy counts suffice** to compute the limiting crossing.
Write $D_E=R_E-Q_E$ for optimal held minus optimal queue-only expected
drops in the [three-relay model](segments.md). Put
$D_d^*(c)=\lim_{E\to\infty}D_E(1-c/E)$ for these ages. Then

$$
 D_d^*(c)=D_1^*(c)+\frac{45}{32}(d-1)c .
$$

The zero $c_d$ of this function is the limit of $E(1-p_E)$.
The following strict intervals have endpoints $b/10^{20}$ and
$(b+1)/10^{20}$.

| Common age $d$ | $b$ | Approximate $c_d$ |
|---:|---:|---:|
| 1 | 18531832467362087265 | 0.185318325 |
| 2 | 6952602083440077567 | 0.069526021 |
| 3 | 4277157812350707857 | 0.042771578 |

Even at age one, pricing every redraw like the first gives a different
answer, $8/43\simeq0.186047$. The occupancies left by earlier redraws
change the expected cost of later ones.

## The four rows

Subtract three drops per all-dead epoch. Count a redraw even if it
repeats the old mask. First consider a schedule with every constant
segment at least $d+3$ epochs long and no redraw between the first
monitoring mask and epoch zero. The masks on these segments are
independent, with weights $(1,5,5,5,5,5,5,1)/32$.

Index rows by the number $k=0,1,2,3$ of occupied queues after settling.
On a nonempty mask the installed exit works and its queue is empty.
On an all-dead mask all three queues fill. The first segment gives
residual means $12/32$ and $17/32$ and initial row distributions

$$
 u=(31,0,0,1)/32,\qquad v=(16,10,5,1)/32
$$

for the held and queue rules respectively. On a nonempty first mask
the held rule stays on A if possible and otherwise takes a live exit.
[Recency](queue-epochs.md) tries A, B, C until one works. On a dead
first mask both fill all three queues.

The next redraw has the following transition rows $H_k,Q_k$ and
mean residual charges $h_k,g_k$. All entries in the table are
**numerators over 32**.

| $k$ | $32H_k$ | $32h_k$ | $32Q_k$ | $32g_k$ |
|---:|---|---:|---|---:|
| 0 | $(16,15,0,1)$ | $45d-3$ | $(16,10,5,1)$ | 17 |
| 1 | $(6,20,5,1)$ | $45d-2$ | $(6,20,5,1)$ | 13 |
| 2 | $(1,15,15,1)$ | $45d-1$ | $(1,15,15,1)$ | 14 |
| 3 | $(1,15,15,1)$ | $45d+31$ | $(1,15,15,1)$ | 46 |

For the held rule, repeat the installed choice until the new mask is
reported. Switch to a live exit only if necessary. On learning of a
dead mask, visit all three lanes once, then hold still. At startup
treat the initial report as new. Consecutive identical masks need no
new response. On a nonempty redraw, precisely the failed exits among
the old occupied set and the blind choice remain occupied. On a dead
draw the residual is $-(3-k)$.

For recency with $k=0$, the search is the initial one again. For
$k=1,2$, all previously occupied lanes and the installed lane precede
any other empty lane in the order after a long run. If the installed
lane fails, the first slot reveals which occupied lanes have cleared.
At $k=1$ a cleared lane has priority over the untested one. If none
cleared, the untested one must work on a nonempty redraw. At $k=2$
any empty lane then works. Hence a failed installed lane costs just
one on nonempty draws. At $k=3$ the first slot always loses an offer
and a failed installation costs one more. These facts give the table,
including the dead storage adjustment. Recency is optimal for all
sufficiently large $E$ at fixed $c$ by the [queue certificate](queue-epochs.md).

## Why the held rule is optimal on separated dates

Give a stronger controller all redraw dates in advance, the first
mask at startup and each later mask at age $d$. Conditional on these
dates, it still has no information about a fresh mask during its
first $d$ epochs. The following argument prices even this controller.

Define $U_0=0$, $U_n=h+HU_{n-1}$. Then
$0\le U_n(k+1)-U_n(k)\le1$. Indeed, for the first two row differences
couple by adding one lane to the set whose failures are counted.
The count increases by one on mass $15/32$ and otherwise agrees.
The charge increases by $1/32$. The last two transition rows agree
and the charge increases by one. Induction proves the bound.

We claim $U_n(k)$ is a lower bound with $n$ redraws still to come
from **any** installation with $k$ full queues just before the first
of those draws. Use induction, fixing any random seed. The $d$ blind
commands may depend on the announced dates. The following costs on
nonempty new masks are unconditional, in units of $1/32$.

* The first command costs at least 30 if its target is empty and 61
  if full. A full target costs one when live and three when bad.
* Each later blind stay costs 45. Each blind change costs at least
  $16+30=46$. By then every live exit has cleared its queue.
* At the first informed epoch, if the last target is bad its queue
  is full. Every command then loses at least one, contributing 15.

After a nonempty draw the failed lanes among the incoming full queues
and the first command stay full. Any extra failed trial can only raise
the lower bound for the next segment by monotonicity of $U_{n-1}$.
With $k<3$, choosing a full first target instead of a fixed empty one
can avoid one such failure on mass $15/32$ at most. This saves at most
15 in the same units by the unit increment bound, less than its
premium of 31. With $k=3$ the full-target price is unavoidable.

On a dead draw ending at $k'$ full queues the residual plus continuation
is at least $k-k'+U_{n-1}(k')\ge k-3+U_{n-1}(3)$. Combining the cases
proves the induction. The first segment obeys the same storage argument.
On a nonempty first mask the cost is at least one if A fails and the
continuation is at least $U_n(0)$. The stated causal rule attains all
these bounds. Announcing the dates therefore has no value here.

## From a fixed schedule to the crossing

Given $n$ internal redraws on a separated schedule, the gap is

$$
 A_n=-\frac5{32}+\sum_{j=0}^{n-1}(uH^j h-vQ^j g).
$$

For fixed $c$, the number $N$ of internal redraws is binomial with
parameters $E-1,c/E$. Failure of the spacing or monitoring condition
has probability $O_d((c+c^2)/E)$ by a union bound on endpoint dates
and close pairs. Every policy has residual at least $-3(N+1)$ by
storage. The causal held rule and recency have absolute residual
$O_d(N+1)$ on every schedule, since only a bounded prefix of each run
can incur nonzero residual. The bounded second moments of $N$ thus
make the exceptional contribution vanish by Cauchy–Schwarz. The same
moment bound permits truncation of the linear-growth sequence $A_n$
when taking the Poisson limit. Hence

$$
 e^cD_d^*(c)=\sum_{n\ge0} A_n\frac{c^n}{n!}.
$$

Changing $d$ adds $45(d-1)/32$ per redraw compared with age one.
At that age the first two increments are $215/256$ and $14365/16384$.
In particular the second derivative of $D_1^*$ at zero is their
difference, $605/16384$. All increments are strictly positive and
exceed $5/32$, since the held charge is at least $42/32$ and the queue
charge is at most $(31\cdot17+46)/32^2$ in expectation. The queue
distribution always has mass $1/32$ at $k=3$. Thus $A_0<0$ and all
later coefficients are positive. The series has a unique positive
zero. Testing fixed $c$ on either side and using [finite uniqueness](segments.md)
gives convergence of the scaled crossing. The formula also gives
$d c_d\to 1/9$ as $d\to\infty$.

[rare_oracle.py](../../scripts/experiments/rare_oracle.py) replays the
queue rows for every settled priority order up to relabeling. Its
function `equal(d, n)` returns $A_0,\dots,A_n$ as exact fractions.
At the table endpoints the script sums through $n=16$. The omitted
positive tail of the displayed series is bounded above by

$$
 \frac{45d+31}{32}\frac{c^{17}}{16!}\frac{1}{1-c/17},
$$

using $A_n\le n(45d+31)/32$. The lower endpoint stays negative after
adding this bound. The upper endpoint is positive before adding it.

## Connected nodes

- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Uses [When remembering the last exit test is optimal](queue-epochs.md)
- Uses [What one rare redraw can cost](../../anchors/rare.md)
- Enables [The cost of the first redraw repeats unchanged](../direct/redraw-price.md)
- Enables [Finite brackets through 1,600 epochs and a hidden-date test](../oracles/rare.md)
- Enables [How the crossing moves when reporting delays grow with the horizon](growing.md)
- Enables [A common dead-time law and different chances of winning](rare-law.md)
- Enables [A limiting crossing with two fast reports and one slow report](slow-limit.md)
- [Research index](../../INDEX.md)

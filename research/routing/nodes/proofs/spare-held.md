---
id: "proof-spare-held"
title: "A short reservation gives the exact price crossing for one spare relay"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-matching-held", "proof-aged-graph", "proof-spare-frontier"]
enables: ["proof-spare-plateau", "causeway-spare", "proof-spare-joint"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/SpareAge.lean", "theorems": ["Routing.SpareAge.increments", "Routing.SpareAge.Table.wait_ge", "Routing.SpareAge.Table.diff", "Routing.SpareAge.Table.probe", "Routing.SpareAge.Table.step", "Routing.SpareAge.Table.tight", "Routing.SpareAge.compare"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/held_spare.py", "command": "python scripts/experiments/held_spare.py", "last_exit_code": 0}]}
extension_hooks: ["H69"]
---

# A short reservation gives the exact price crossing for one spare relay

At a total floor of $5/4$, the two controllers exchange places exactly once.
The critical scaled report age is the unique solution of
$$
 \boxed{101e^{\alpha_*}+35\alpha_*=109},\qquad
 0.057568936240168542<\alpha_*<0.057568936240168543.
$$
When a previously used relay first reports failure, leave its source
free for up to one report delay. This preserves the option to return
as soon as the relay reports success again. That option has a calculable
value even though the controller never sees a queue.

Use the [held matching model](matching-held.md) on $K_{2,3}$ with
independent fair exit bits at a redraw, three slots per epoch, no setup,
and idling allowed. Residents retry even if the source leaves. The held
controller sees all masks through date $n-a$ before epoch $n$, its own
actions and independent randomness, with no other feedback. The common
age $a\ge1$ is integral and fixed within a run. Use stationary monitoring,
initially empty queues and final recovery. Write $y,t$ for
expected deliveries and attempts per slot across both sources, and take
$r\to0$, $Er\to\infty$, $ar\to\alpha$. Put
$$
 z=e^{-\alpha},\qquad
 \rho(\alpha)=\frac{3(1-z)+\alpha z}{2(1+z)}.
$$

**Theorem.** For $0\le\alpha<\log(3/2)$ the held optimum at $y\ge5/4$
has limiting inferior at least $3+\rho(\alpha)$. For
$0\le\alpha\le1/8$ it converges to **exactly** $3+\rho(\alpha)$.
The [queue frontier](spare-frontier.md) gives limiting price $3+2/35$.
Consequently the held controller is cheaper below $\alpha_*$ and the
queue controller is cheaper above $\alpha_*$ throughout this common
feasibility interval. They tie in the limit at $\alpha_*$. Indeed
$\rho-2/35$ has the sign of $101e^\alpha+35\alpha-109$, strictly
increasing through zero. The [capacity law](aged-graph.md) gives
$1+3z/8>5/4$ throughout. No exact held price above $1/8$ or finite
feasibility at the capacity endpoint is needed for this comparison.

## The price of selecting a vacant blocked relay

Use finite clocks
$$
 p=1-r,\quad h=r/2,\quad q=1-h,\quad d=a-1,\quad
 \beta=(1+p^a)/2,\quad \delta=1-\beta.
$$
An individual bit flips with probability $h$. Let $u_1,u_0$ be the
mean numbers of selected labels per epoch on live and dead reports,
respectively. Write $B_{jn}$ for selection of an initially empty relay
$j$ on a copy of a failed exit in epoch $n$, and $\bar B_j$ for its
mean over epochs and randomness. Uniformly over held policies,
$$
\begin{aligned}
 y &= \beta u_1+\delta u_0+O(r+1/E),\\
 t-3y &= u_1+u_0-y+\frac2r\sum_j\bar B_j+
          O\bigl(r+1/(Er)\bigr). \tag{1}
\end{aligned}
$$
For the first line count live opportunities using the dated posterior.
A blocked admission increases occupancy, and an entering resident on a
live exit leaves. Each kind of event occurs at most once per constant
stretch per relay. For the second line first-hop rejections per slot
equal $u_1+u_0-y$. Without setup a relay has three failed exits in an
epoch exactly when full at its end, and zero otherwise. Thus mean
failures differ from mean entering occupancy by at most $3/E$ in total.
Selections of initially empty relays differ from $y$ by $O(r+1/E)$
by the same change count. Substitute the
[per-relay occupancy balance](matching-held.md) and count two successful
hops per admission including recovery.

Fix a label and a date $n$. Let $x$ be its bit at $n-a$ and $g$ the
number of consecutive unselected epochs immediately before $n$, capped
at $d$. Set $g=d$ before any use. Define, for $0\le g\le d$,
$$
 D_1(g)=1-p^d-q^g(1-p^{d-g}),\qquad
 D_0(g)=1+p^d-q^g(1+p^{d-g}).
$$
Extend these functions constantly beyond $d$. Given the controller's
history, on selecting the relay the conditional mean of $2B_{jn}$
is at least $pD_x(g)$, with equality for every live report.

To see this, the chance of a blocked exit at $n-1$ is $(1\mp p^d)/2$
with the minus sign for $x=1$. Subtract the probability of a resident.
For $g<d$, the last use ended with a resident exactly on failure at
$n-1-g$. It remains through $n-1$ with conditional probability $q^g$,
giving the subtracted term $q^g(1\mp p^{d-g})/2$. For $g=d$ an
occupant can survive only from a dead report, with probability at most
$q^d$. The new flag is a copy with probability $p$. This calculation
conditions on the full dated history and seed, which fix every command
in the unreported interval without revealing its innovations.

## Why a probe during a dead report cannot escape the bound

Let $L$ have the geometric law $\Pr(L=k)=h q^{k-1}$ on $k\ge1$.
Define a potential for each report and gap by
$$
 F_1(g)=D_1(g),\quad F_0(g)=\mathbb E D_1(g+L),\quad V=F_0(0).
$$
The dead-report potential is the expected charge on first reported
revival if the source waits. Both potentials lie in $[0,1]$ and
$F_0(d)=F_1(d)$. The key inequality is
$$
 F_0(g)\le D_0(g)+V. \tag{2}
$$
With $\Delta$ the forward difference, for $g<d$,
$$
 \Delta D_1(g)=h q^g(1+p^{d-g-1}),\qquad
 \Delta D_0(g)=h q^g(1-p^{d-g-1}).
$$
Both vanish beyond the cap. Since $q-h=p$, direct substitution gives
$$
 q\Delta D_0(g)=q\Delta D_0(g+1)+h\Delta D_1(g+1).
$$
This includes $g=d-1$ when $d>0$, where both sides vanish. The
recursion $F_0(g)=qF_0(g+1)+hD_1(g+1)$ gives
$$
 \Delta F_0(g)=q\Delta F_0(g+1)+h\Delta D_1(g+1).
$$
Backward induction from the cap yields
$\Delta F_0(g)\le q\Delta D_0(g)\le\Delta D_0(g)$.
Sum from zero to get (2).

For one step, add the conditional expected change in $F$ to the
charge $D_x(g)$ for a use, zero charge for an idle. The next gap
is zero after a use and $g+1$ after an idle, with constant extension.
The next reported bit stays the same with probability $q$.

| Report | Idle | Use |
|---|---:|---:|
| Live | At least $0$, equal at the cap | $hV$ |
| Dead | $0$ | At least $-hV$ |

The live idle bound uses $F_0\ge F_1$ and monotonicity. A live use
cancels the current potential and leaves mean $hV$. A dead idle
is the recursion, and a dead use pays at least
$D_0(g)+qV-F_0(g)\ge-hV$ by (2). The estimate allows arbitrarily
frequent probes, including single-epoch commands.

Sum over epochs and labels. The potentials telescope with a bounded
endpoint error. Multiplication by $p/r$ gives
$$
 \frac2r\sum_j\bar B_j\ \ge\ c_E(u_1-u_0)-O(1/(Er)),
 \qquad c_E=\frac p2 V.
$$
In particular, (1) gives
$$
 t-3y\ge(\delta+c_E)u_1+(\beta-c_E)u_0-
 O\bigl(r+1/(Er)\bigr). \tag{3}
$$
As $c_E\le1/2$ and $\beta-\delta\to z>2/3$, eventually
$\beta(\beta-c_E)-\delta(\delta+c_E)=\beta-\delta-c_E>0$.
The coefficient per delivery is smallest on live reports. Substitution
of $y$ gives the lower premium $(\delta+c_E)/\beta$ up to vanishing
error at the floor.

Finally $\Pr(L>g)=q^g$, so summing the increments gives
$$
 V=h\sum_{g=0}^{d-1}q^{2g}(1+p^{d-1-g})
   \longrightarrow \frac{1-z+\alpha z}{2}.
$$
Indeed $q^2-p=r^2/4$ permits replacing $q^{2g}$ by $p^g$ with total
error $O(r^3d^2)$. For $d>0$ this gives
$(1-p^d+rdp^{d-1})/2$ before the error. For $d=0$ the sum is empty.
Thus $(\delta+c_E)/\beta\to\rho(\alpha)$.
The extra premium over [pricing rejections alone](aged-graph.md) is
$(1-z+\alpha z)/(2(1+z))$, positive at every positive age here.

## A matching attaining all the equalities

Protect every label with $g<d$. Use it if its report is live and
reserve a source without sending if it is dead. Fill any remaining
source positions with other live reports, using a fixed tie order.
There are at most two protected labels by induction, since new uses
occupy only unreserved positions. This also defines the rule for
$d=0$ with no protected labels. Every use is on a live report, every
live idle occurs at the cap, and both the conditional charge bound
and the potential table are exact. Hence (3) is an equality up to its
error with $u_0=0$.

It remains to check the floor, since a reservation consumes a source
position. Write $N$ for the number of live reports, $R$ for the
number of reservations and $U=\min(N,2-R)$ for actual uses at one
epoch. Pointwise
$$
 \min(N,2)-U\le RN/2.
$$
For $N\le2$ this follows from $(2-R)(2-N)\ge0$, and for $N>2$
the loss is at most $R$. In this policy $\mathbb E[RN]=\mathbb E R$
at every date. Indeed a particular reservation has a last use
$k$ epochs ago, $1\le k\le d$, with a live report then and $k$
dead reports since. Conversely these conditions imply the reservation
because the rule never uses a dead report. The first change forces a
redraw. Conditional on this bit history and the past through that use,
the other two reported bits are still fair at the current date.
Conditioning also on the intervening redraw flags proves this directly,
as the other bits of the last redraw are independent of that label.
Their conditional expected count is one. Summing over labels and
possible last uses gives the identity.

A use $k$ epochs ago creates this reservation with probability
$h q^{k-1}$. Averaging and allowing for the horizon cutoff,
$\bar R\le(1-q^d)u_1\le dh u_1$. Since
$\mathbb E\min(N,2)=11/8$, we get
$$
 u_1\ge\frac{11/8}{1+dh/2},\qquad
 \liminf y\ge\frac{11(1+z)}{16(1+\alpha/4)}.
$$
The last expression exceeds $5/4$ for $0\le\alpha\le1/8$.
At zero it is $11/8$. For positive ages use
$11(1+z)>11(2-\alpha)\ge20+5\alpha$ on that interval.
Thus this policy meets the actual finite floor eventually, with room
to spare at the crossing.

## Verification scope

[SpareAge.lean](../../lean/Sea/SpareAge.lean) clears common denominators
in the charges and potentials. With stay and flip weights $Q,H$,
`increments` checks the local difference identity before the cap,
using $U=hq^g$ and $W=U p^{d-g-2}$ up to a common scale.
The terminal case has zero differences. For a table satisfying the
stated monotonicity, boundary and two recursions, `Table.wait_ge`,
`Table.diff`, `Table.probe`, `Table.step` and `Table.tight` verify
the induction, all four one-step estimates and the reservation
equalities. Theorem `compare` checks the coefficient comparison
in (3). Conditioning, telescoping, feasibility and passage to the
limit are proved above.

The [rational calculator](../../scripts/experiments/held_spare.py)
propagates the hidden bit and occupancy for 3,060 intervening command
histories. It checks 2,448 single-label actions and 28,800 state visits
in finite reservation runs, including the joint moment $\mathbb E[RN]$.
A Taylor sum with a geometric remainder certifies the displayed bracket
for $\alpha_*$.

## Connected nodes

- Uses [The full cost and delivery boundary for a held matching on any bipartite graph](matching-held.md)
- Uses [A graph scaling law for stale reports](aged-graph.md)
- Uses [Exact delivery and transmission cost on a circuit with one spare relay](spare-frontier.md)
- Enables [At a finite report age, stale information stops saving transmissions](spare-plateau.md)
- Enables [Why the best use of a spare relay changes at ten slots](../../causeways/spare.md)
- Enables [When one queue policy beats every eligible held policy on both measures](spare-joint.md)
- [Research index](../../INDEX.md)

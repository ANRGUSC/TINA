---
id: "proof-sharp-fixed"
title: "One unresolved lane gives the sharp queue price above half rate"
state: "S7"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-fixed-rate", "proof-fixed-early"]
enables: ["causeway-rate", "oracle-rate-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/SharpRate.lean", "theorems": ["Routing.SharpRate.merge", "Routing.SharpRate.keep", "Routing.SharpRate.cubic", "Routing.SharpRate.residual"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/sharp_fixed.py", "command": "python scripts/experiments/sharp_fixed.py", "last_exit_code": 0}]}
extension_hooks: ["H59"]
---

# One unresolved lane gives the sharp queue price above half rate

An extra unit of expected delivery above half the offers costs
**$3+482/1815$ attempts** in the limit of rare but numerous redraws.
A 21-state lower certificate and a separate 81-state policy check
give explicit errors for finite runs.

Use the [fixed-persistence model](fixed-rate.md). Write $r=1-p$,
$H=3E$, $y=\mathbb E Y$, $t=\mathbb E T$, and $P$ for the least
queue-only $t/y$ at the floor $y\ge\rho H$. Put
$$
 \delta=482/1815,\qquad
 a_\rho=3+\delta\left(1-\frac1{2\rho}\right).
$$
For $0<r\le1/2$ and
$1/2\le\rho\le31/32-19(r+p/E)/96$,
$$
 \boxed{a_\rho-\frac{9992/605}{3\rho Er}
 \le P\le
 a_\rho+\frac1{3\rho}\left(\frac{2056/605}{Er}
                  +\frac{28427}{11616}r\right).}
$$
The lower bound needs only feasibility and $0<r\le1/2$.
At every fixed $1/2\le\rho<31/32$ this proves convergence to
$a_\rho$ when $r\to0$ and $Er\to\infty$. The limiting least
attempts per offer are $3\rho+\delta(\rho-1/2)$.
A single coin between two deterministic schedules suffices.

## The information that should remain hidden

The [18-state bound](fixed-rate.md) gives the sender all past
copy-or-redraw flags and proves the smaller premium $211/825$.
It can be too generous when one lane is full and two have been
tested live. Suppose the two working lanes are $i,j$. The sender
can change from $i$ to $j$, serving on $j$ without testing $i$.
A copy and a fresh mask with only $j$ live then give identical
observations. Revealing the flag immediately lets the sender
decide whether to go back to $i$ using information it would
ordinarily lack.

Give the sender an extra message after each epoch. The original
sender could ignore the messages. The usual states have a
stationary mask conditioned on the tested-live and full tags.
Add a state in which one lane is full, $j$ is live and $i$ is
**unresolved**. The current mask has weights
$$
  \Pr(\{i,j\})=\frac{32p+5r}{32p+10r},\qquad\Pr(\{j\})=\frac{5r}{32p+10r}.
$$
Use an untested stationary prior just before traffic. Its first update
still has the stationary law. The initial tags are all untested.
The three possible installations give three new states.
The following message rule closes the 21 states under every
three-slot decision tree.

1. From a known pair with the third lane full, suppose only $j$
   of that pair is tested. If $j$ works and the resident stays
   blocked, group the copy with **both** compatible redraws.
   They give the same observed path. This creates the unresolved
   state with the displayed odds.
2. In an unresolved state, a copy with $i$ untested preserves the
   odds. If $i$ is tested and $j$ is skipped, use the grouping
   from step 1 with roles exchanged on the old pair component.
   The common old component weight cancels. The old singleton
   component is excluded from this grouping.
3. Otherwise reveal the flag and, in an unresolved state, the
   old component too. The remaining current mask law is again
   stationary conditioned on its tested bits. On a redraw start
   its tags afresh.

A test includes service of every resident. The message arrives
after all three choices, so within the epoch the sender sees
only queue observations. The [calculator](../../scripts/experiments/sharp_fixed.py)
checks every resulting message group symbolically. For an ordinary
state it verifies proportionality to the restricted stationary
law on all compatible masks. In an unresolved state it cross-multiplies
the two mask weights. The 2,825 checks include 43 new groupings,
60 preservations and 2,722 ordinary outcomes.

## The lower inequality

For one epoch use the charge
$G=T-(3+\delta)Y+3\delta/2$, counting admissions and prepaying
their exits. Let $u=1-2r$, $v=2r$, $L=3630$. The script supplies
two integer vectors $A,Z$ and verifies
$$
 V=(uA+vZ)/L,\qquad
 r\,\mathbb E G+\mathbb E V(s')-V(s)\ge0.
$$
To see the integer test, express the transition numerators as
quadratics in $u,v$. Ordinary states have a linear copy-or-redraw
law, multiplied by $u+v=1$. Unresolved states have linear prior
weights $64u+37v,5v$ followed by a linear transition. In both cases
the sum of the quadratic weights is a positive common denominator.
Multiply the inequality by that denominator and $2L$.
A world of weight $w$ contributes
$$
 w\big(2u A(s')+v(2Z(s')+LG)\big)
$$
before subtraction of the starting potential. For each monomial
$u^3,u^2v,uv^2,v^3$ the recursion minimizes over all current
commands after summing hidden outcomes. It optimizes continuation
commands separately only for different observed queues.
All $21\cdot4$ minima are nonnegative.

The potential starts at zero and never exceeds $9992/605$.
Summing gives $t-(3+\delta)y+\delta H/2\ge-(9992/605)/r$.
This proves the lower bound by $y\ge\rho H$.

## A matching upper inequality

Use the [recency rule that switches on all-full observations](fixed-early.md).
A state $(q,i,z)$ consists of the occupied set, installation and
preceding mask in current priority order. Let $C$ be the deterministic
successor on a copy and $R$ the fresh-draw expectation operator.
The script checks that $C^2s$ has either a live installation or
three full queues. Set
$$
 W(s)=\frac1{3630}(0,15840,35280,59952)_k,
 \qquad k=|q(C^2s)|.
$$
Writing $G_C,G_R$ for the respective mean charges, put
$$
 e=G_C+RW-W,\qquad B=e+e\circ C.
$$
The 81 physical rows give $W\circ C=W$ and $e(C^2s)=0$.
Thus $B-B\circ C=e$. For $V=W+rB$ this cancels the entire
linear term in $r$ and leaves
$$
 r\,\mathbb E G+\mathbb E V(s')-V(s)
 =r^2(G_R+RB-G_C-B\circ C)
 \le r^2\,28427/11616.
$$
The same checks give $V\ge0$ throughout and initial mean at
most $2056/605$. Summing proves the asserted upper error for
the total charge. This rule delivers at least
$H[31/32-19(r+p/E)/96]$ in expectation by the loss bound.

The [one-lane policy](fixed-rate.md) has $y=(H+1)/2$ and total
mean charge $-(1+\delta)/2$. If its delivery count already meets
the floor, it costs less than 3 per delivery. Otherwise mix it
with the recency policy to reach $y=\rho H$ exactly. Averaging
the charge bounds and dividing by $\rho H$ proves the upper bound.

[SharpRate.lean](../../lean/Sea/SharpRate.lean) checks the odds
identities, the cubic inequality from coefficient bounds and
the cancellation of the linear term. The message rule, posterior
enumeration and numerical row bounds are supplied above and in
the calculator.

## Connected nodes

- Uses [A higher delivery floor can reverse the winner at fixed persistence](fixed-rate.md)
- Uses [A single queue policy wins through 85 percent copying](fixed-early.md)
- Enables [The price of a delivery guarantee](../../causeways/rate.md)
- Enables [Replaying the delivery-floor and graph results](../oracles/rate-audit.md)
- [Research index](../../INDEX.md)

---
id: "proof-return-spares"
title: "Exact hidden prices with few extra relays"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-return-rank", "proof-multi-graph", "sea-return-probe", "proof-return-flag"]
enables: ["oracle-return-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/ReturnProbe.lean", "theorems": ["Routing.ReturnProbe.opener", "Routing.ReturnProbe.Model.exchange", "Routing.ReturnProbe.Cover.extend", "Routing.ReturnProbe.transport", "Routing.ReturnProbe.force", "Routing.ReturnProbe.Step.branches", "Routing.ReturnProbe.Step.propagate", "Routing.ReturnProbe.Step.preserve", "Routing.ReturnProbe.Step.stationary", "Routing.ReturnProbe.Rounds.bounds", "Routing.ReturnProbe.Rounds.loss"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Exact hidden prices with few extra relays

Let $d$ be the number of usable relays and $M$ the largest number
that can receive first hops together. Put $k=d-M$. With independent
common live probability $s\in(0,1)$ and $c=(1-s)/s$, the
[hidden labelled program](multi-graph.md) is exact at **every slope**
whenever
$$
                            ck\le1.                          \tag{1}
$$
For example, at $s=2/3$ two extra relays are allowed at any rank.
At $s=9/10$ the allowance is nine. This controls a different parameter
from the [bounded-rank test](return-rank.md).

Use unit buffers, optional idling, mandatory retries, free changes and
terminal recovery. The feasible first-hop sets may be any fixed
downward-closed family. Each epoch has $b\ge2$ slots. On the common
clock with redraw probability $r$, take $r\to0$ and $Er\to\infty$ over
$E$ epochs. The gain $g$ maximizes the program score $\lambda y-f$
for expected deliveries $y$ and failed exits $f$ per slot.

## How many labels can still be untested?

First take $\lambda>c$, put $q=1-s$, $\mu=s\lambda-q>0$, and choose
a stationary Bellman solution with a tight row at every state.
Normalize $V(\varnothing,\varnothing)=0$. All probe rows have zero
reward and zero elapsed time. A hold is the first row on which the
gain $g$ is charged. Its fresh branch reveals every test through the
first disagreeing slot, or all tests of the schedule on agreement.

Let $X$ be a full fresh live mask and define
$$
                        C=-\mathbb E V(X^c,X).
$$
Every fresh test tree, starting empty and revealing only inspected
outcomes, has mean terminal value between $-C$ and zero. The upper
bound follows from the probe inequalities. For the lower bound,
continue the tree by testing every unseen label. This can only lower
the mean, and the completed state has the full fresh law.

Start at empty marks and follow tight probes until choosing the first
tight hold. Stop **before executing it**. Every path does reach a hold
since each probe adds a new mark and there are only $d$ labels.
Write $N$ for the number tested, $F,L$ for their failed and working
sets. Repeated conditioning at these finitely many tight probes gives
$$
 \mathbb E V(F,L)=0,\qquad
 \mathbb E |L|=s\,\mathbb E N,\qquad
 \mathbb E |F|=q\,\mathbb E N .
$$
There is no gain charge during this discovery. At the terminal hold,
the fresh mean is at most zero and the copy service at most $|L|$.
Thus $g+V(F,L)\le\lambda |L|-|F|$. Averaging gives
$g\le\mu\,\mathbb E N$. Permanently using a maximum feasible set,
sending only when vacant and otherwise letting the resident retry,
gives $g\ge\mu M$. Consequently
$$
                 \mathbb E N\ge g/\mu\ge M .
$$
Complete this particular tree by revealing its $d-N$ missing labels.
The [one-probe estimate](../sea/return-probe.md) charges at most $c$
per forced label. Hence
$$
           0\le C\le c(d-\mathbb E N)
                     \le c\left(d-\frac g\mu\right)\le ck.   \tag{2}
$$
The middle bound can also certify a particular slope beyond (1).

## A common interval for all fresh branches

At any state with $i$ unmarked compare adding $i$ as a failed resident
or as a working label. Any hold in the failed state can be played
unchanged in the working state, omitting the retry and ignoring $i$.
This earns one more unit of copy score. Both fresh means lie in
$[-C,0]$, even though the two stopping rules may now differ.
Thus if $C\le1$ the new hold is at least as good.

Induct on the remaining unmarked labels. A tight probe in the failed
state tests a different label and can be copied in the working state,
with the same probabilities. Along with the hold comparison this
proves that the failed state has value at most the working state.
A second induction compares the unmarked state with the working state.
A hold can ignore the new working mark and a probe of any other label
can be copied. A tight probe of $i$ itself gives a mean of the two
marked values, at most the working one.

When a tight hold uses only $P\subseteq L$, it is available with
the same value at $(F,P)$. The resulting lower bound on $V(F,P)$
and monotonicity in the working marks imply $V(F,P)=V(F,L)$.
The same hold therefore remains tight after an undetectable redraw.
The [queue return construction](multi-graph.md) uses no rechecks
in this case. It attains $g$ with queue feedback alone.

For $0\le\lambda\le c$, set $g=0$ and
$V(F,L)=\lambda |L|-|F|$. Each new test has expected increment
$\mu\le0$, so the probe inequalities hold and all fresh means are
nonpositive. A hold's copy reward is at most $V(F,L)$, proving
feasibility. Idling at empty marks attains zero. This needs no
everywhere-tight monotonicity assertion at low slopes.

Thus (1) gives all supporting scores, and by the
[convex floor argument](multi-graph.md) all minimum prices at positive
feasible delivery floors, including capacity.

## How small can a counterexample be?

For $s\ge1/2$ put $n=\lfloor1/(1-s)\rfloor$. The [rank theorem](return-rank.md) covers $M\le n+3$. The present result covers $d-M\le n-1$ since $s/(1-s)=1/(1-s)-1$. Failure of both conditions would require $M\ge n+4$ and $d-M\ge n$. Consequently **every matching graph on at most $2n+3$ usable relays** has the exact labelled price formula, regardless of the number of sources and the pattern of edges. That means seven relays at $s=1/2$ and twenty-three at $s=9/10$. This is a lower bound on the size of a possible counterexample. Existence above it remains open.

## Connected nodes

- Uses [A return theorem through rank five for fair exits](return-rank.md)
- Uses [An exact certificate for hidden changes on a matching graph](multi-graph.md)
- Uses [The loss from forcing a single probe](../sea/return-probe.md)
- Uses [How much can perfect change notifications save on an arbitrary graph?](return-flag.md)
- Enables [Independent replay of the queue price and report-age results](../oracles/return-audit.md)
- [Research index](../../INDEX.md)

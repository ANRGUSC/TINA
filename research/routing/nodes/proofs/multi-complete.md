---
id: "proof-multi-complete"
title: "An exact price calculator for any complete matching graph"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-multi-uniform", "proof-multi-graph", "proof-multi-four"]
enables: ["causeway-multi", "oracle-multi-audit", "proof-return-frontier"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/multi_complete.py", "command": "python scripts/experiments/multi_complete.py", "last_exit_code": 0}]}
extension_hooks: []
---

# An exact price calculator for any complete matching graph

With two sources, fair bits and ten slots per epoch, a **fifth relay
first reduces price above $809/512$ deliveries per slot**. At $3/2$
the price remains $332375/107586$ attempts per delivery. At $13/8$,
the four-relay capacity, the fifth relay saves $234577/2982928$
attempts per slot. The new capacity is $57/32$.

The [calculator](../../scripts/experiments/multi_complete.py) uses
the [complete-graph equations](multi-uniform.md) on $K_{m,d}$ with
$1\le m\le d$, integer $b\ge2$ and a rational live probability
$0<s<1$. The iid bits share one hidden redraw clock. Matching changes
are free, idling is permitted and every resident retries. Prices are
limits as $r\to0$ and $Er\to\infty$, including terminal recovery.

## Calculate a floor or a whole boundary

Run from the routing directory with Python 3.

```sh
python scripts/experiments/multi_complete.py --sources 2 --relays 5 --slots 10 --live 1/2 --floor 3/2
```

The JSON uses exact fractions. The optional `--live` defaults to $1/2$.
Omit `--floor` for just the full boundary and its certificates. A floor
above capacity returns `infeasible`. At zero the attempts per delivery
are undefined, recorded as `null`.

* `vertices` lists deliveries $y$, failed exits $f$, attempts $2y+f$
  and price. `edges` gives a supporting slope $\lambda$, gain $g$
  and bias vector for each consecutive pair. The edge inequality is
  $f\ge\lambda y-g$.
* `answer` uses zero-based indices `left` and `right`. Choose the
  right policy once at startup with probability `right_probability`,
  otherwise choose the left. Here the two points are
  $(839/640,89/64)$ and $(424631/282880,46265/28288)$, with right
  probability $53482/53793$. Their edge has slope $23090/17931$ and
  gain $21337/71724$. Thus $f=117203/71724$ at the requested floor.
* Each interior policy table uses `state_order` pairs $(h,l)$ of
  failed and working marks. In `probe_or_hold`, an empty list means
  probe one unmarked label. A nonempty list is the sequence of nested
  send counts on a copy, repeating its last count through slot $b$.
  For example, `[0,2]` lets the residents retry alone on opening,
  then sends to two known working labels. `[0]` idles throughout.

Use the [queue implementation](multi-graph.md), retaining actual label
identities. When any expected result changes, finish the batch and
use observations from this epoch to start a new table lookup. A hold
that omits known working labels has a `return_live_counts` entry keyed
by its state index. After a silent observation, the scheduled checks
retest omitted labels until a failure or until that many live labels
have been reached, starting with the last send count. If the two
counts agree, no extra check is needed. On success keep the same hold.
The named endpoint policies are silence, operating a fixed matching,
and full search until $m$ work or all $d$ have been tested.

## Why policy iteration suffices

Let $q=1-s$. Only slopes $\lambda\ge q/s$ are needed since a fixed
matching mixed with silence gives the first segment. For the search,
**force a probe while $h+l<m$**. This avoids a difficulty with policies
whose different starting states enter disjoint recurrent classes.

Under every such policy $(0,m)$ is reachable from every state with
positive probability. Follow successful probes until a hold and give
the hold an all-live redraw. This clears all failures. If more than
$m$ live labels remain, continue to the next hold with all probes
successful. Its all-live redraw now tests at most $m$ distinct labels
because there were no residents. From any smaller all-live count the
forced probes can reach $(0,m)$. Thus every evaluated policy has a
single recurrent class containing the same reference state. Every
cycle includes a hold because probes strictly increase the mark count.

For the chosen rows let $P$ be their transition matrix and $T$ the
column equal to one on holds and zero on probes. Use exact rational
elimination to solve
$$
 (I-P)V+Tg=R,\qquad V(0,m)=0.
$$
Two right sides give deliveries and failures separately. Their linear
combination gives the score for any slope. The matrix is nonsingular
after replacing the reference bias column by $T$. Indeed, summing the
homogeneous equations against an invariant law gives $g=0$ since
holds have positive mass. A harmonic vector on this chain is constant,
and the reference fixes it. Solving the transposed system also checks
nonnegative stationary frequencies, unit total hold mass, every
balance equation and both reported rates.

Change a row only for a strict improvement in $R+PV-Tg$, using the
backward recursion for nested sends. For an updated policy with
matrix $P'$ the old vector has nonnegative residual
$D=R'+P'V-T'g-V$. Summing against the new invariant law shows the
gain cannot fall. At equal gain $V'-V$ equals the expected accumulated
$D$ until first hitting the common reference state. It is nonnegative
everywhere and strictly positive at any changed state away from the
reference. A strict change at the reference would raise the gain,
since that state has positive invariant mass. Hence no policy repeats.
The policy list is finite and ties retain the current row.

The forced probes preserve optimality. Normalize the resulting bias
at empty marks. Every fresh batch of at most $m$ tests from empty
has mean bias zero by the probe equalities. The same holds for
stopping adaptively by test $m$. In a state with $n=h+l<m$, any
hold therefore scores at most $\lambda l-h-g$ including future bias.
Probing through $m$ and then holding all marked working labels gives
at least this much plus $(m-n)(s\lambda-q)$. The latter is nonnegative.
The calculator checks **all** inequalities again by a forward recursion
including those initially excluded. For each selected hold it also
verifies the equal-value return and any intervening probe equalities.

## Certifying every edge

Start with silence, the fixed point $(ms,mq)$ and the
[least-cost capacity policy](multi-uniform.md). At each candidate
chord solve the support at its slope. Equality certifies the chord by
interpolation. A strictly greater gain supplies a new point between
the two endpoints, so split there. The endpoints belong to the lower
boundary of the finite occupation polygon. Each split adds a new
deterministic policy point. Remove collinear points, then expose each
intermediate corner at the midpoint of its two adjacent slopes.
At this slope every attaining choice, including any required return,
has the same delivery and failure rates. This avoids relying on which
end of a tied edge a solver happens to select.

The five-relay example has ten vertices including silence. Its first
six agree with the [four-relay boundary](multi-four.md) through
$(809/512,3133/1792)$. The next slope is $144178/100387$, strictly
smaller than the slope to the four-relay endpoint
$(13/8,1377/728)$. Convex interpolation gives the claimed first
strict improvement and saving at that endpoint.

Running without arguments replays seven instances and checks 6,390
explicit hold inequalities in addition to the compact verification.
It also tests zero and infeasible floors. The search uses no external
solver. Its dense rational systems grow with $(d+1)(d+2)/2$ states.
The number of policy changes and the size of the exact integers can
make large instances expensive. The output describes limiting rules,
with no finite-horizon approximation guarantee from this calculator.

## Connected nodes

- Uses [Two counts price every complete matching graph](multi-uniform.md)
- Uses [An exact certificate for hidden changes on a matching graph](multi-graph.md)
- Uses [When to try the fourth relay](multi-four.md)
- Enables [Can a retry on one route save attempts on a different route?](../../causeways/multi.md)
- Enables [Independent replay of the shared and mixed observations](../oracles/multi-audit.md)
- Enables [When a fifth relay first lowers the price on an asymmetric graph](return-frontier.md)
- [Research index](../../INDEX.md)

---
id: "oracle-multi-return"
title: "Does a silent redraw reveal too much to the optimizer?"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-multi", "proof-multi-graph", "proof-multi-twin", "proof-multi-four", "friction-multi-basis"]
enables: ["causeway-multi", "oracle-multi-audit", "friction-return-low", "oracle-return"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/multi_oracle.py", "command": "python scripts/experiments/multi_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Does a silent redraw reveal too much to the optimizer?

**Pass on 57 exact support checks.** A controller can keep the old
schedule when all observed outcomes agree. In every check below the
schedule remains optimal even if the analysis has just erased unused
live marks. A stronger shortcut [fails on five labels](../friction/multi-basis.md).
There is no inference here from small graphs to all graphs.

Use the [matching queues](../proofs/matching-queue.md) with free changes,
optional idling, automatic retries and independent bits on one redraw
clock. With $b$ slots per epoch take $r\to0$ and $Er\to\infty$. Maximize
$\lambda y-f$ in expected rates per slot, where $y$ counts deliveries
including terminal recovery and $f$ counts attempts in excess of $2y$.
The controller can delete rejections. Count admissions for deliveries
and failed exits for $f$.

## A sufficient test for keeping the same schedule

Let $x=(F,L)$ record failed residents and marked working labels. A hold
$a=(A_1,\ldots,A_b)$ schedules matchable subsets of $L$. On a fresh
mask observe **all** the tests in the first disagreeing slot and stop,
or use the marks at the end if there is no disagreement. Denote this
new state by $X_a$. A candidate support $g$ and bias $V$ must satisfy
$$
 \begin{aligned}
 V(x)&\ge q V(F\cup\{i\},L)+sV(F,L\cup\{i\}) \quad(i\notin F\cup L),\\
 g+V(x)&\ge \frac{\lambda}{b}\sum_j|A_j|-|F|+\mathbb E V(X_a).
 \end{aligned}
$$
Here $s$ is success probability and $q=1-s$. Check equality for some
action at every state. For the control with a redraw flag after opening,
stop the fresh branch at the end of that first slot.

Suppose a tight hold uses union $U=\bigcup_j A_j$. The entire right hand
side is identical at $(F,U)$, so $V(F,U)\ge V(F,L)$. If $V$ is
nondecreasing in the live set, equality follows. That hold is still
tight with only $U$ marked. A queue sender can therefore commit to the
same schedule until an observed change, then follow tight probes and
choose a new hold. The test covers **every** tied maximizing hold.
It is a sufficient case of the [return condition](../proofs/multi-graph.md).

The [independent replay](../../scripts/experiments/multi_oracle.py)
checks the stronger pair
$$
 V(F\cup\{i\},L)\le V(F,L)\le V(F,L\cup\{i\}).
$$
Only the second inequality is needed above. Both signs pass 9,585
stationary comparisons. The selected holds use a proper subset
of the live marks in 554 cases. For each selected hold the code runs
the queues against every fresh mask and a following copy. It keeps the
same schedule on silence, including when some old marks disappear.
There are 68,064 such replays, of which 6,209 have no visible change
and no flag.

## Computing and testing the candidates

The code enumerates matchings by advancing one source at a time.
Finite iteration from zero suggests which states might have equal
bias and which actions to use. It solves the corresponding linear
equations with $V(\varnothing,\varnothing)=0$. To verify the answers
it expands the vector back to labelled states, maximizes over all
probes and all slot sequences, and tests the equations in exact
arithmetic. No equality of values suggested by the finite iterations
is taken on faith.

For the maximization, expose $F\cup A_1$ together on the fresh branch.
Treating a change on an automatic retry as a reason to cancel a
simultaneous admission would wrongly improve the bound. In each later
slot, let $C$ be the union of earlier sends and $D=A_j\setminus C$.
Only the probability $q^{|F|}s^{|C|}$ of agreement reaches this slot
on the fresh branch. Add to the previous expected bias
$$
 q^{|F|}s^{|C|}\left[\mathbb E V(F\cup D^-, C\cup D^+)-V(F,C)\right],
$$
where $D^-,D^+$ partition the new batch by failure and success. Use
the new union $C\cup D$ in the next slot. This recursion retains idle
slots and repeated tests in the final verification. For generating
candidates, a slot after opening with no new test can move to the
end and serve a largest matchable subset of the final union. This
keeps both the order and grouping of new observations.

The following supports at $b=10$, $s=1/2$, $\lambda=63/50$ use the
same matching menu in both columns. The two-component case uses
one redraw for all six labels.

| Source neighborhoods | Hidden redraw | Flag after opening |
|---|---:|---:|
| $ABC,ABC$ | $67/256$ | $131/500$ |
| $ABC,ABC,DEF,DEF$ | $222785631931/425264384000$ | $131/250$ |
| $ABC,BCD,CDE$ | $1289519/2880000$ | $43/96$ |

The other 51 checks comprise the five-label counterexample, 23
supporting slopes on $K_{2,4}$ at $b=3,9,10,17,18$, and three prices
per four-label menu at ten slots. The latter give a comparison on
two graphs of the same rank.

| Source neighborhoods | $63/50$ | $3/2$ | $4$ |
|---|---:|---:|---:|
| $AB,ACD$ | $67/256$ | $7490071/12796000$ | $12393/2800$ |
| $ABC,ABD$ | $67/256$ | $4457/7168$ | $3355/728$ |

These 57 checks test 6,291 labelled states in all. The formulas
in the [general reduction](../proofs/multi-graph.md) justify transfer
of a tight certificate to the queue limit. Finite iteration alone
would give no such transfer.

## Exhaustion on four usable relays

There are nine matching menus up to relabelling. To see why four
sources suffice for their enumeration, fix a maximum matching $M$.
Given another matching using a source outside $M$, follow its edge
and alternate with edges of $M$. The path cannot end at a relay
outside $M$, since that would augment $M$. Swapping the path replaces
one source by a source in $M$ and preserves the covered relays.
Iterate to restrict every relay set to the sources in $M$. The code
then enumerates all multisets of one through four nonempty source
neighborhoods and removes duplicate menus under permutations.

A separate finite test applies the same two inequalities as a
backwards recursion for one through four redraw rounds. It uses
$s=1/4,1/2,2/3,9/10$, $b=2,3,10,18$ and prices
$(q/s)\{1,63/50,4\}$. All 432 settings pass 186,624 sign comparisons
and 17,642 checks of selected holds with a smaller live union.
These counts belong to the finite experiment. They do not assume
that a controller observes the end of an actual redraw stretch.

## Connected nodes

- Uses [What can one group learn from another group's retries?](../../anchors/multi.md)
- Uses [An exact certificate for hidden changes on a matching graph](../proofs/multi-graph.md)
- Uses [The value of a third automatic retry on a shared clock](../proofs/multi-twin.md)
- Uses [When to try the fourth relay](../proofs/multi-four.md)
- Uses [Every matchable first probe is tight](../friction/multi-basis.md)
- Enables [Can a retry on one route save attempts on a different route?](../../causeways/multi.md)
- Enables [Independent replay of the shared and mixed observations](multi-audit.md)
- Enables [Every tight solution can be monotone in the live marks](../friction/return-low.md)
- Enables [When a failed resident is worth more than a working relay](return.md)
- [Research index](../../INDEX.md)

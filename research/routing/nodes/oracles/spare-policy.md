---
id: "oracle-spare-policy"
title: "Replaying the queue schedules on labelled relays"
state: "S7"
track: "oracle"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-spare-biased"]
enables: ["causeway-spare", "oracle-spare-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/spare_policy.py", "command": "python scripts/experiments/spare_policy.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Replaying the queue schedules on labelled relays

The [policy replay](../../scripts/experiments/spare_policy.py) checks the
constructive side of the [one-spare frontier](../proofs/spare-frontier.md).
It takes schedules and target coordinates from
[the calculator](../../scripts/experiments/spare_frontier.py). For each
schedule it computes deliveries and raw attempts independently from
slot-by-slot queue updates. **The controller receives no mask or redraw flag.**

## What the controller sees

Let the circuit have $m+1$ labels and rank $m$, with $f$ additional
unconstrained labels. Changes are free. In every slot send to each
vacant auxiliary label. After the opening slot, the auxiliary queues
give the current failure vector. On the circuit remember which labels
were actually tested in the preceding epoch, starting with any fixed
$m$. A resident tests itself. All other tests require sending to an
empty label. Break ties by label order.

* The fixed schedule operates the same $m$ circuit labels every slot.
* Full search fills up to $m$ empty circuit labels in every slot. Prefer
  previously tested labels, using the preceding epoch's set at the
  opener and the current epoch's set thereafter.
* A tuple schedule opens with $m$ tests including all residents, giving
  priority to previously tested labels. If all $m+1$ are occupied,
  they all retry. When only $m$ were tested last epoch the same $m$
  open this one. In subsequent slots use up to $m$ tested empty labels.
  In slot two also test the remaining label, if any, under either
  condition below.

For the tuple schedule, let $i$ be the number of circuit failures in
the opener and $k$ the tuple entry indexed from zero by the **current**
number of live auxiliaries. The first condition is $1\le i\le k$.
The second is that all circuit labels were tested last epoch, at least
one circuit resident entered this epoch, and the entire queue vector
is unchanged after the opener. This compares individual auxiliary
bits, even when two different outcomes have the same live count.
Either condition leaves room for the extra test.

For each command the physical update forms the union of the old
residents and newly selected labels. Each member attempts one exit.
Its successes are deliveries, and its failures are the next queues.
Raw attempts count the selected labels plus the size of this union.
The replay checks vacancy and rank on every slot. Final recovery
changes either total by at most the number of labels.

## Why the replay can use independent masks

A state $i$ at an epoch boundary records the full labelled queues and
the circuit labels tested during that epoch. From every reachable state
and every concrete mask $z$, run the same controller for three epochs
with that mask. Write $J(i,z)$ for the state after epoch two, and
$R(i,z)$ for either reward in that epoch. The replay verifies that
epoch three gives the same state and rewards. Thus further copies do
too. Include both first- and second-epoch successors when enumerating
states, so consecutive redraws stay within the check.

Weight every mask by its product probability $p_z$. For each reward
solve for a mean $A$ per epoch and a function $V$ with initial value
zero satisfying
$$
 A+V(i)=\sum_z p_z\bigl(R(i,z)+V(J(i,z))\bigr).
$$
The program merges identical weighted rows with identical rewards
during elimination. It checks both solutions by exact substitution on
**every original labelled state**. The comparison uses $A/b$ for
each coordinate.

To justify the limit, start a run at epoch one and at each redraw,
even if the new mask equals the last. Assign every epoch of that run
the settled reward computed at its start. This changes expected totals
by $O(1+Er)$ since only the first epoch of each run can differ.
Sum the equation over run starts in expectation. The fresh mask is
independent of the entering state. The potential terms telescope
except at the endpoints and when a run has just one epoch before the
next redraw. The expected number of such consecutive starts is
$O(1+Er^2)$. Thus the expected sum of settled rewards minus $A$ over
run starts is $O(1+Er^2)$.

Equivalently sum these centered rewards at run ends. For every epoch
except the last, the next redraw independently makes it a run end
with probability $r$. The last endpoint costs a bounded term.
Dividing by $Er$ gives mean reward error $O(r+1/(Er))$ per epoch,
which vanishes on the stated clock.

## Coverage

The deterministic JSON records 15 parameter choices, 67 schedules,
2,634 reachable labelled states counted across the runs and 106,440
state and mask pairs. All delivery, attempt and ratio checks agree.
The cases include ranks one through three, the fair two-source cases
at $b=2,3,9,10$, and biased masks with one and two auxiliaries.
Twelve schedules have nonconstant tuples. For example at $m=2$,
$s=2/3$, $b=8$, $f=2$ the replay checks both $(1,0,0)$ and $(1,1,0)$.
This verifies attainment in the enumerated instances. The general
converse is in the frontier proof.

## Connected nodes

- Uses [Exact price on every bipartite graph with one spare relay](../proofs/spare-biased.md)
- Enables [Why the best use of a spare relay changes at ten slots](../../causeways/spare.md)
- Enables [Independent replay of the waiting rules and price thresholds](spare-audit.md)
- [Research index](../../INDEX.md)

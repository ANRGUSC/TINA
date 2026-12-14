---
id: "proof-queue-support"
title: "How to price queue histories using the full mask posterior"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-rate-dual", "oracle-rate", "sea-epoch"]
enables: ["proof-rate-frontier"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/queue_support.py", "command": "python scripts/experiments/queue_support.py", "last_exit_code": 0}]}
extension_hooks: []
---

# How to price queue histories using the full mask posterior

**At six offers and copy probability $1/2$, 78 states across the
six decision times suffice to optimize any linear price.** The sender
sees only the pre-offer queues, remembers its actions and knows the
time. For price $\theta$ minimize $t-\theta y$, where
$y=\mathbb E Y$ and $t=\mathbb E T$ include final recovery.
At $\theta=7449/2575$ two minimizing programs have different delivery
rates.

| Tie choice | $y$ | $t$ |
|---|---:|---:|
| Smaller $y$ | $5/2$ | $107/16$ |
| Larger $y$ | $5135/1024$ | $14297/1024$ |

The [supporting line](../sea/rate-dual.md) certifies the segment
between them. The larger program gets weight $512/2575$ for a target
of three deliveries. Its probability refers to an initial independent
coin, so both programs can use the same physical observations.

## What a queue observation reveals

Write A, B, C as bits $4,2,1$ in this calculator. Let $q$ mark occupied
relays, $i$ the installed route and $w$ the eight integer weights
of the conditional law of the current live mask. Initially $q=0$,
$i=4$ and $w=W=(1,5,5,5,5,5,5,1)$. The [short history example](../oracles/rate.md)
shows why remembering only each lane's latest test can lose information.

For command $j$, the tested relays are $U=q\cup\{j\}$ on a stay and
$U=q$ on a change. Observing $q'$ means exactly $U\setminus m=q'$ for
the current mask $m$. Keep
$$
 r_m=w_m\mathbf 1_{U\setminus m=q'}.
$$
Within an epoch set $v=r$. At a boundary followed by another offer
first filter on this observation and then predict. For $p=a/b$,
$D=32b$, the resulting weights are
$$
 v_z=32a r_z+(b-a)W_z\sum_m r_m.
$$
An independent redraw may return the same mask. Drop impossible
observations. Otherwise store $w'=v/g$, where $g$ is the greatest
common divisor of the entries. The next installed route is $j$.

Condition on any history with positive probability and fix the
private seed. The action is then fixed before service. The filter
uses precisely the next observation, and the mask transition depends
on the old mask alone. Thus at a fixed slot any two histories with
the same $(q,i,w)$ have the same immediate costs and the same joint
law of the next observation and state for every command. Previously
incurred costs add a constant to each continuation. Induction from
the last slot gives identical attainable continuation values for the
two histories, including both ways of resolving a price tie.

## Why relay labels can be removed

Simultaneously permute the queue bits, installed route, actions,
live masks and the corresponding eight weight entries. Admission and
service commute with this permutation. The redraw law is invariant,
the copy test is equality and the gcd is unchanged. The filter thus
returns the permuted child with the original branch probability.
The number of admissions, rejections and failures is unchanged.
Relabeling every observation and command of a continuation gives
a bijection of continuation trees preserving both objective totals.

Move the installed route to bit 4. Of the two remaining permutations
take the lexicographically smaller pair of queue mask and weight
vector. Break any further tie by the tuple of physical lanes.
The resulting states at one slot form the rows of the decision table.
Even if two observations lead to one row, keep the weight of each
observation in the sum. To execute a policy, recompute the permutation
on the physical history and translate the row's selected action back
to its physical lane. This uses no information about hidden exits.
A remaining tie in the table goes to the first canonical command.

## Integer backward induction

Let $A$ indicate admission, $J$ rejection and $F_m=|U\setminus m|$
failed exits. Charge $(A,2A+J+F_m)$. The [packet ledger](../sea/epoch.md)
counts the two successful hops once per admission. This pays for
recovery in advance while residents continue trying during all setups.

At a slot with $h$ inter-epoch transitions still ahead, store a pair
of numerators over denominator $(\sum_m w_m)D^h$. For each action form
$$
 D^h\sum_m w_m(A,2A+J+F_m)+\sum_{q'}g_{q'}V_{q'}.
$$
Here $V_{q'}$ is the chosen pair at the child, with no continuation
after the final slot. Within an epoch the child denominator uses
$D^h$ again. Across a boundary it uses $D^{h-1}$ and the predicted
weight vector already contains the factor $D$. In either case the
branch weight removed by dividing out the gcd is restored exactly by
$g_{q'}$. The code checks that the child masses with those factors
sum to the parent mass, multiplied by $D$ only at a boundary.

For $\theta=u/v$, $v>0$, compare the resulting pairs by
$(vT-uY,Y)$ or $(vT-uY,-Y)$. For maximum delivery with cheapest
tie use $(-Y,T)$. These lexicographic comparisons are preserved by
addition and multiplication by positive branch weights. Optimizing
each observed child and then choosing the current command is therefore
exact over arbitrary causal programs. Divide the root pair by
$32D^{E-1}$. The graph depends on the horizon and copy probability,
so multiple prices reuse it. Each pass uses a constant number of
integer operations per row, with growing integer sizes.

## Replay and scope

Run [queue_support.py](../../scripts/experiments/queue_support.py)
from the research directory. The first command checks every edge
of the [independent lower chains](../../scripts/experiments/rate_oracle.py)
in 11 short cases and replays the returned policies on all
positive-probability mask paths. Replay charges physical first hops
and occupied exits slot by slot, then drains once. The second command
reproduces the larger point in the table.

```sh
python3 scripts/experiments/queue_support.py
python3 scripts/experiments/queue_support.py --epochs 2 --copy 1/2 --price 7449/2575 --side max --trace 0 4 4 5 0 0
```

The pre-offer masks include the initial zero. This prefix gives
`ACCBCC`. On slot four the change to B allows both A and C to
clear. Slot five can therefore return to a lane observed working.
The function `support(E,p,price,side)` returns the exact pair and
`witness(E,p,price,side).trace(queues)` returns a command string.
Omit the price for the delivery maximum.

At $p=1/2$ the state counts summed over all slots for $E=2,3,4,5,6$
are $78,408,2020,10365,54410$. The table includes histories after
every possible action. Memory can grow rapidly beyond five epochs.
The quotient gives a finite algorithm at each horizon without a
uniform bound on the number of posteriors.

## Connected nodes

- Uses [One supporting line certifies a delivery floor](../sea/rate-dual.md)
- Uses [Raising the delivery floor can reverse the cost ranking](../oracles/rate.md)
- Uses [What one held relay command costs](../sea/epoch.md)
- Enables [An exact finite optimizer for a required delivery rate](rate-frontier.md)
- [Research index](../../INDEX.md)

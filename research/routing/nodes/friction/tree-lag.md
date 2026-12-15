---
id: "friction-tree-lag"
title: "Sufficiently old reports always bound tree deliveries from below"
state: "S5"
track: "sea"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-tree-lag"]
enables: ["oracle-tree-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_lag.py", "command": "python scripts/experiments/tree_lag.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Sufficiently old reports always bound tree deliveries from below

**Target 3, rung 2.** There is no universal lower bound on tree deliveries by an optimal remote controller at any report ages, even infinite ones. This rules out the proposed two-sided comparison without an error term. It includes the smallest window and permits a zero switching margin. The [replacement](../proofs/tree-lag.md) separates the information in one local acknowledgement from the cost of the rule using it.

Use the [local radio](../sea/tree-model.md) with independent fair redraws on each edge, at any fixed rates strictly between zero and one. All probabilities below are strictly between zero and one. A remote controller chooses a route every frame. It can ignore all reports and use a fixed route. This lower bound applies with or without immediate local acknowledgements, and also with delayed service receipts. The tree controller hears its own attempted edge immediately. No one sees the queues of others for free. A local queue sender would pay for its messages on this radio and is outside this comparison.

## Direct receivers

Offer one packet every frame. Any finite retry cap and any positive buffer suffice to keep the source active. Let the two possible probabilities be $(1/10,7/10)$ on $A$ and $(3/10,9/10)$ on $B$. Neither route wins everywhere. Their stationary means are $2/5$ and $3/5$.

Use initial costs 10, initial parent $B$, the fixed rule with $W=1$, gain one ($g=10$), failure sample 50 and strict margin $0\le\theta<40$ in tenths. There are no relay broadcasts in this direct case. Until the first failure on $B$ the parent stays there. That failure makes its cost 50 and forces a switch to $A$. The frozen cost on $B$ is now at least every future cost on $A$. A tie keeps the incumbent. The number of initial turns on $B$ has expectation at most 10 by the uniform failure floor. Coupling to the always-$A$ tape bounds the difference in expected cumulative successes by 10 at every horizon.

The limiting tree rate is therefore $2/5$. Every optimal remote rate is at least $3/5$. Already for $N>50$ the same strict ordering holds in expectation. This is a failure of control even though the initial incumbent was the better fixed choice. With symmetric direct links of equal means the same absorption instead attains that mean, strictly below every finite common-age value in the [symmetric calculation](../proofs/tree-lag.md).

## Two hops with paid, lossy broadcasts

Use both relays, $K=R=1$, a simultaneous broadcast from each relay every third frame starting at frame 2, delay one, and exactly one arrival on each frame without broadcasts. No arrivals occur on broadcast frames. Every data frame ends empty because each attempted hop either succeeds or exhausts its cap that frame. Two control turns per three frames are charged even on loss. Reverse probabilities are the corresponding entrance probabilities. Use the same data estimator and margin as above, $B_{\rm beacon}=1$, initial estimates 10 and either incumbent. The probability pairs are

| Edge | Low | High |
|---|---:|---:|
| $SA$ | $1/4$ | $1/3$ |
| $SB$ | $2/3$ | $3/4$ |
| $AD,BD$ each | $7/10$ | $4/5$ |

At every state, choosing path $B$ gains at least $(2/3)(7/10)-(1/3)(4/5)=1/5$ over $A$ in conditional expected deliveries. Even a fully informed remote controller gains nothing from changing that fixed route. All report ages give the same optimal rate with this calendar, $(2/3)(17/24)(3/4)=17/48$.

Take a broadcast frame $c$ and the next one $c+3$. Require both messages at each to be received, the potential $SB$ attempt at $c+2$ to succeed, the $BD$ attempt there to fail, and the potential $SB$ attempt at $c+4$ to fail. Conditional on the hidden probability tape the probability of this event is at least
$$
 ((1/4)(2/3))^2(2/3)(1/5)(1/4)=1/1080 .
$$
The controls at $c+3$ are consecutive receptions following those at $c$. They reset both entrance estimates to 10 at $c+4$, regardless of any earlier losses. If all of $c+1,c+2,c+4$ used $B$, the latest reported $BD$ estimate is 50 and the failure at $c+4$ makes the total 100. The cost via $A$ is at most 60, as exit data estimates never exceed 50. A switch at $c+5$ is forced. Thus the event forces at least one choice of $A$ in these four data frames. This argument charges **choices**. The expected delivery gap follows by conditioning on the states and history before each choice, without conditioning that gap on the forcing event.

Use disjoint six-frame blocks starting at $c=2,8,14,\ldots$. Linearity of expectation gives a limiting inferior expected shortfall per frame of at least $1/(6\cdot1080\cdot5)=1/32400$. The beacons can repeatedly repair an abandoned estimate and the obstruction still persists. This example uses the fixed data update. For the retained update a distinct loss even with symmetric links is proved in the [ACK comparison](../proofs/tree-lag.md).

## Checks and scope

The [exact script](../../scripts/experiments/tree_lag.py) passes 320 direct scripts and 108 paid diamond scripts through the packet simulator at margins 0 and 15, including 24 where the fourth choice is forced after three choices of $B$. The persistent gaps follow from the arguments above. These are controlled examples with specified clocks and traffic. See the [source comparison](../oracles/tree-literature.md) for the separate protocol settings and prior work.

## Connected nodes

- Uses [What one noisy acknowledgement buys between two report ages](../proofs/tree-lag.md)
- Enables [What was checked in the local feedback cycle](../oracles/tree-audit.md)
- [Research index](../../INDEX.md)

---
id: "anchor-controller"
title: "Five mixed-age routing examples"
state: "S0"
track: "anchor"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-information", "proof-feedback"]
enables: ["sea-telemetry", "proof-controller-cases"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "anchors/scripts/mixed_anchors.py", "command": "python anchors/scripts/mixed_anchors.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Five mixed-age routing examples

Run [mixed_anchors.py](scripts/mixed_anchors.py) to check the fractions and print deterministic JSON.
The examples concern one packet, one forwarding decision and a fixed set of feasible paths.

## Shared model

For each named branch $i$, the data path is **s → i → g**. At slot $t=12$ the
entry FIFO has capacity 3 including service and a publicly scheduled backlog
$q_i<3$. The exit has capacity 1 and is empty. Backlogs are known to the
controller before issuing the decision and reveal nothing about exit states.
The local rule uses only the shortest entry queue. Ties break alphabetically.

The control graph has directed paths **A → u → v → C**, **E → v → C**,
**B → C**, **D → C** and **C → s**. Each hop takes one slot, with no loss,
contention or computation delay. Reporter $i$ measures its own exit at times
congruent to its phase $\phi_i$ modulo $P=4$. Controller C sends the chosen
branch at slot 11. The return takes $b=1$, while the upstream distances
for A, B, D and E are 3, 1, 1 and 2. A report arriving exactly at 11 is usable.

- The sample cutoff is $L_i=t-b-d_i$.
- The latest timestamp is $\tau_i=L_i-((L_i-\phi_i)\bmod P)$.
- The age when forwarding is $a_i=t-\tau_i$.

Every exit is stationary and fair on good (G) and bad (X). Each step independently
keeps the previous sign with probability 1/2 or redraws a fair sign otherwise.
The probability of no redraw for $h$ slots is $2^{-h}$. Hence the conditional
probability of a wrong sign is $w(h)=(1-2^{-h})/2$. The probability of X is
$w(h)$ after G and $1-w(h)$ after X. Exits are independent except in example 4.
Sampling times and queues provide no additional state evidence.

Examples 1–4 score the path at forwarding time by $2+q_i+K\mathbf{1}\{S_i(t)=\mathrm{X}\}$,
where $S_i(t)$ is the exit sign and $K=16$. The plug-in rule substitutes
the reported sign. The Bayes rule minimizes the conditional expected score
using all available information. Example 5 evaluates elapsed travel time.

## 1. Equal mean ages give different risks

Use B and E with zero entry backlogs. The mean error averages the two sign
error probabilities. The probability of at least one error is $1-(1-w(a_1))(1-w(a_2))$.
The last column averages the minimum expected score over all four equally
likely report pairs.

| Phases (B,E) | Ages | Mean age | Mean error | At least one error | Bayes cost |
|---|---|---:|---:|---:|---:|
| (2,0) | (2,4) | 3 | 27/64 | 171/256 | 9 |
| (1,1) | (3,3) | 3 | 7/16 | 175/256 | 19/2 |
| (2,3) | (2,5) | 7/2 | 55/128 | 347/512 | 9 |
| (1,0) | (3,4) | 7/2 | 29/64 | 359/512 | 19/2 |

For example, when ages differ, choose the exit with the newer report if it reports G and
the other exit otherwise. The selected exit's average bad probability is
$w(a_{\min})/2+1/4$. The final two rows both use mixed ages on the same graph.

## 2. Three different routes for the same observation

| Branch | Phase | Timestamp | Age | Queue | Report | Probability bad | Plug-in score | Expected score |
|---|---:|---:|---:|---:|:---:|---:|---:|---:|
| A | 3 | 7 | 5 | 1 | G | 31/64 | 3 | 43/4 |
| B | 2 | 10 | 2 | 2 | G | 3/8 | 4 | 10 |
| D | 2 | 10 | 2 | 0 | X | 5/8 | 18 | 12 |

Plug-in selects A, Bayes selects B and local selects D. Conditional on these
reports, the excess expected costs relative to B are 3/4 for A and 2 for D.
The report vector occurs with probability 1/8.

## 3. A boundary where plug-in is optimal

Take B and E, phases (1,1), both ages 3, queues (0,0), reports (G,X).
Plug-in scores (2,18) and posterior scores (9,11) both select B. With equal
ages, equal backlogs and a common positive penalty, posterior scores are a
positive affine transformation of the plug-in scores for every report pair.
This equality of decisions allows nonzero prediction error.

## 4. One reporter can reveal another exit's state

Take A and B, phases (3,2), queues (1,0), ages (5,2), reports (G,X).
Let the two exits share one sign process. The observations G at 7 and X at 10
have joint probability $w(3)/2=7/32$. Treating them separately gives scores
(43/4,12) and selects A. Given X at 10, the Markov property gives both exits
bad probability 5/8 at 12. The correct scores (13,12) select B.
The same conditioning issue arises if a visible backlog conveys state information.

## 5. Actual FIFO travel time can change the optimum

Reuse example 2. Each entry serves one packet per slot. Earlier packets finish
at their branch node. No further traffic enters. The tagged packet starts
exit service after $q_i+1$ slots. Its service time is 1 or $1+K$, fixed by
the sign at service start. The relevant prediction horizons are now
$h_i=a_i+q_i+1$, giving $(7,5,3)$. Expected times are $2+q_i+Kp_i$ with bad probabilities
(127/256,31/64,9/16).

| Penalty | A | B | D | Shortest expected time |
|---:|---:|---:|---:|:---:|
| 16 | 175/16 | 47/4 | 11 | A |
| 128 | 133/2 | 66 | 74 | B |

At 16, A beats D by 1/16. At 128, plug-in still selects A and local still
selects D. These examples do not model steady-state queue feedback or drops.

## Connected nodes

- Uses [Two limits on information advantages](../nodes/sea/information.md)
- Uses [Sharp delay thresholds with arbitrary later feedback](../nodes/proofs/feedback.md)
- Enables [Which measurements can influence this command?](../nodes/sea/telemetry.md)
- Enables [Five controller examples on a directed graph](../nodes/proofs/controller-cases.md)
- [Research index](../INDEX.md)

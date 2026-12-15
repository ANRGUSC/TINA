---
id: "causeway-age"
title: "When do two stale reports cost a delivery?"
state: "S8"
track: "causeway"
status: "verified"
branch_budget_remaining: null
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["anchor-age", "proof-age-payoff", "sea-age-rank", "oracle-age-census", "friction-age-circuit"]
enables: ["oracle-age-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/AgeExample.lean", "theorems": ["Routing.AgeExample.gain", "Routing.AgeExample.no_common", "Routing.AgeExample.dependent", "Routing.AgeExample.series_joint"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/age_census.py", "command": "python scripts/experiments/age_census.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When do two stale reports cost a delivery?

A controller can serve a centre link or two leaves together. The centre conflicts with each leaf. The leaves do not conflict with one another. Each live link chosen earns one unit. A current observer knows the live set. A held controller chooses before seeing the two current leaf bits.

## Four possible worlds

Suppose the centre is known live. Let $m_{ij}$ be the posterior mass of the leaf pair $ij$, with common denominator $D=\sum m_{ij}>0$. The two choices give these rewards.

| Live leaves | Neither | Left only | Right only | Both |
|---|---:|---:|---:|---:|
| Centre | 1 | 1 | 1 | 1 |
| Leaves | 0 | 1 | 1 | 2 |
| Best with live information | 1 | 1 | 1 | 2 |

Always choosing the centre loses $m_{11}/D$. Always choosing both leaves loses $m_{00}/D$. A randomized choice averages these losses. The optimum loss is **the smaller of the two**. With both masses positive, no single choice wins in every possible world.

For a concrete observation start with all three live. At the next epoch copy the mask with probability one half or redraw three independent fair bits. Observe only that the centre is still live. This event has probability $3/4$, so the chance of a copy given the observation is $2/3$. In twelfths the four masses are $1,1,1,9$. Live information scores $21/12$, the leaves $20/12$ and the centre $12/12$. The gain is $1/12$. Multiplying the two failure probabilities would give only $1/36$ because the leaves share the hidden redraw.

## Why the conflict list misses this loss

The only minimal forbidden pairs are a centre with a leaf. Neither contains two stale labels. Instead write $R(S)$ for the largest number of live links a feasible action can serve when $S$ is live. With the centre fixed live, the four ranks are $1,1,1,2$. Their diagonal sums differ. The two sums here are $3$ and $2$. In general the diagonals are $R(S)+R(S\cup\{i,j\})$ and $R(S\cup\{i\})+R(S\cup\{j\})$, for any $S$ missing $i,j$, including backgrounds with other stale labels live. Any fixed choice has equal diagonal sums since its score adds the contributions of individual labels.

This test is exact for any nonempty finite menu scored by live hits when all completions have positive probability. If every stale pair has equal rank diagonals on every background, the gain from adding one stale label stays unchanged as any other stale label is added. Fix the current live set $B$. Mark each stale label that alone raises $R(B)$ by one. Adding any set of stale live labels raises the rank by exactly the number marked in that set. Choose an optimum when precisely the marked stale labels are live. It must earn $R(B)$ on $B$ and take every mark. It therefore wins on every completion. This proves both directions.

To transfer the test to delayed observations, independently redraw the entire set at each boundary with probability $r$ and otherwise copy it. Suppose the youngest stale report is $d$ epochs old. Let $g$ be the expected loss with only the current labels visible. Even revealing all redraw dates leaves at least $[1-(1-r)^d]g$ loss. On a redraw since that report, only the current labels are known about the last draw. Conversely one may always ignore the stale reports.

In the limit $r\to0$ group all vanishing scaled ages with the current reports. Grant their exact bits in the lower bound. If $rd\to c>0$ the factor tends to $1-e^{-c}$, strictly positive. If there is a common winner, apply it with the latest fast reports. The expected loss is at most the number of labels times the probability of any redraw since the oldest fast report, tending to zero. With no stale labels the same last argument suffices.

## Replay the example

From `research/routing` with Lean 4.19 and Python 3.10 or later, run

```sh
python scripts/experiments/age_census.py
cd lean
lake build Causeway.AgeExample
lake env lean --stdin <<'LEAN'
import Causeway.AgeExample
#print axioms Routing.AgeExample.gain
#print axioms Routing.AgeExample.no_common
#print axioms Routing.AgeExample.dependent
LEAN
```

[AgeExample.lean](../lean/Causeway/AgeExample.lean) imports just [AgeDecision.lean](../lean/Sea/AgeDecision.lean), uses integer masses and proves the table calculation and the strict obstruction. The [enumeration](../scripts/experiments/age_census.py) checks the posterior, ten age pairs and every split of every nonempty deletion-closed family through six elements up to relabelling, with exact labelled counts. The separate [AgeRank.lean](../lean/Sea/AgeRank.lean) proves the general finite pair test in `Routing.AgeRank.zeroLoss_iff_noPair`. The probability model and passage to limits are written proofs.

## Connected nodes

- Uses [A conflict, a silent entrance and a masked change](../anchors/age.md)
- Uses [An age–capacity theorem for scheduled networks with finite storage](../nodes/proofs/age-payoff.md)
- Uses [Four ranks witness a strict information loss](../nodes/sea/age-rank.md)
- Uses [When can one choice serve every completion?](../nodes/oracles/age-census.md)
- Uses [The circuit test suffices for every deletion-closed family](../nodes/friction/age-circuit.md)
- Enables [What was checked in the age and feedback cycle](../nodes/oracles/age-audit.md)
- [Research index](../INDEX.md)

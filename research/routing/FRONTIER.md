# Research queue

Scores are unification + blocker removal + falsifiability − redundancy.
Each component ranges from 1 to 5. This cycle admits scores of 11 or higher.
Each branch has two abstraction revisions available.

| Priority | Candidate | Score | Route |
|---:|---|---|---|
| 1 | Stale relay assignments versus fresh occupancy | 5+5+5−1 = 14 | Structural |
| 2 | Failure prefix, bypass and the last-slot boundary | 5+4+5−1 = 13 | Direct |
| 3 | Does withholding alone improve admission? | 4+4+5−1 = 12 | Structural |
| 4 | Packet simulation with local feedback and aged reports | 4+4+4−1 = 11 | Direct |

Start with the [five traces](anchors/ANCHORS.md). Keep the finite-queue extension
separate from TINA's exogenous quadratic model. Require identical arrival and
link opportunities for paired comparisons. Count unsuccessful transmissions and
avoid treating resident packets as losses.

## Second round

The initial traces motivate four tests with a direct counterexample or proof target.

| Candidate | Score | Budget |
|---|---|---:|
| Delayed observation with adaptive suffix after a shared prefix | 5+5+5−1 = 14 | 3 |
| Tandem buffers under differential forwarding | 5+5+5−1 = 14 | 2 |
| Markov flips and a causal ACK rule | 5+5+5−1 = 14 | 2 |
| Compute response delay from live link updates and a parent margin | 5+5+4−1 = 13 | 2 |

## Boundary checks

| Candidate | Score | Budget |
|---|---|---:|
| All histories under independent fair interference | 5+5+5−1 = 14 | 2 |
| General queue capacities in the Markov comparison | 5+4+5−1 = 13 | 2 |
| Held packets, stopped observations and recovery probes | 4+5+5−1 = 13 | 2 |

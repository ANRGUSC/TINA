---
id: "oracle-fixed"
title: "Five million executions test the half guarantee and its limits"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-fixed", "proof-timing"]
enables: []
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/fixed.py", "command": "python scripts/experiments/fixed.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Five million executions test the half guarantee and its limits

Start at a stable occupancy $x$. Close all exits. Process every letter of a prescribed word, admitting one packet if the source has space and consuming the letter even on refusal. Relax fully after each offer using any legal serial transfers. Let $A$ count admissions, $y$ be the final state, $F$ its full vertices, and $d(S)$ the number of offers at vertices in $S$. Against any reordering of those offers,

$$\mathrm{OPT}\le A+d(V\setminus F)\le 2A.$$

Every stable boundary is a lower bound on subsequent states. A move crossing it downward would already have been legal at that boundary. Thus $x\le y$ and any vertex that ever refused remains full. Every offer outside $F$ succeeded.

Now track $\sum_v\min(q_v,y_v)$ in the comparison schedule. It starts at $|x|$, cannot exceed $|y|$, and rises by one on each admission into $F$. A decrease would require a transfer with $q_u\le y_u$ and $q_v\ge y_v$. That transfer would have room and sufficient pressure at $y$, contradicting stability. Hence at most $|y|-|x|=A$ comparator admissions occur in $F$. The argument only needs the fixed execution to be stable at refusals and at the end. The comparator can interleave freely.

### Sharpness and timing

Take capacities $(2,1,1)$, unit-gap arcs $0\to1,0\to2$, exit penalties $(1,0,0)$ and the live base $(1,0,0)$. Word 01 can send its first offer toward vertex 1, causing a refusal there. The other transfer admits both offers. Word 10 always admits both. Opening exits returns to the base and delivers the accepted count.

If refusal is allowed before settling, a center of capacity two starting at one and pointing to $m$ empty unit leaves accepts only one of $m+1$ center offers when all moves are postponed. Full relaxation accepts all. Even exhausting the offered vertex's outgoing moves is insufficient. Add an upstream root of capacity three starting at two, with a unit-gap arc to the center. Offer $m+2$ times at the root. With center-to-leaf moves deferred, the first offer fills the center and the second fills the root. Every later offer fails. Full relaxation admits all $m+2$.

### Exhaustive check

Run [fixed.py](../../scripts/experiments/fixed.py) for deterministic JSON. The script expands every word including the empty word and every legal relaxation, retaining duplicate endpoints from distinct transfer sequences. For each start and demand it compares the best such execution with a separate calculation in which the next source adapts to the state and an adversary controls every transfer. Both optima agree throughout the grid.

| Vertices | Capacities | Maximum word length |
|---|---|---:|
| 1 | 0 through 7 | 8 |
| 2 | 0 through 5 | 8 |
| 3 | 0 through 2 | 6 |
| 3 | 0 through 3 with maximum 3 | 3 |
| 4 | Three selected graphs | 5 |

The first four rows use sorted capacities and all effective directed edge and positive penalty choices. Across 1,594 graphs and 48,299 stable starts, 5,014,681 start-word pairs yield 5,090,779 executions. Among 1,148,028 start-demand pairs, 56,833 have unequal best and worst counts and 3,961 attain the positive factor of two.

## Connected nodes

- Uses [Every prescribed order gets at least half the adaptive optimum](../proofs/fixed-order.md)
- Uses [Deferring transfers can cost an unbounded factor](../proofs/timing.md)
- [Research index](../../INDEX.md)

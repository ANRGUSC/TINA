---
id: "oracle-age"
title: "Common walks, discarded samples and correlated exits"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-decisions", "sea-forecast"]
enables: ["refuted-younger", "proof-posterior", "proof-simulation", "audit-controller"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/DecisionPaths.lean", "theorems": ["Routing.Decision.Law.path_regret", "Routing.Decision.Law.common_walk_iff", "Routing.Decision.Law.strict_iff_cut"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/age_oracle.py", "command": "python scripts/experiments/age_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Common walks, discarded samples and correlated exits

Run [age_oracle.py](../../scripts/experiments/age_oracle.py) for deterministic JSON and exact checks. The route
tests enumerate walks. The report tests enumerate sign histories, weighting
each stay by 3 and each flip by 1.

## When can a single walk match perfect information?

Fix a finite directed graph with an $s$–$t$ path. Each world has nonnegative
additive arc costs. A report class with positive mass must choose a single
walk before departure. Drop vertices that cannot reach $t$. For each supported
world $w$ let $D_w(v)$ be its shortest distance to $t$. Then
$R_w(uv)=c_w(uv)+D_w(v)-D_w(u)\ge0$. On every completed walk these charges sum
to its excess cost over $D_w(s)$ by cancellation.

The minimum conditional regret is therefore the shortest distance at prices
$\mathbb E[R_w(uv)\mid\text{reports}]$. Deleting cycles cannot increase it.
Independent randomization only averages the regrets of the available walks.
It vanishes exactly when the arcs tight in **every positive-mass world** connect
$s$ to $t$. A zero-mass class contributes nothing. An infeasible graph has no
such decision problem.

For arcs $sa,sb,st,ab,ba,at,bt$, allow absence or any binary cost pair and use
world masses 2 and 1. The script compares direct costs on all completed walks
through five hops with backward relaxation on weighted charges and a separate
search for a common tight walk. This includes every simple path. Among
$5^7=78{,}125$ instances, 1,385 are infeasible, 63,496 have zero regret and
13,244 have positive regret. Of the feasible cases, 15,244 have tied optimal
walks within the bound and 1,680 admit an optimal walk with a repeated vertex.

Three limits of simpler tests follow.

- **Pairwise agreement.** After a free common prefix $sx$, use three free branches
  ending in exits with cost vectors $(1,0,0),(0,1,0),(0,0,1)$ in equally likely
  worlds. Every pair shares an optimum, yet the regret is $1/3$. A free cycle
  through $x$ and a dead end change nothing. A bit at $x$ revealing whether the
  first exit costs 1 eliminates regret if the suffix can still be chosen.
- **Restricting the menu.** For three parallel arcs and equiprobable cost rows
  $(0,3,1),(3,0,1)$, the third arc uniquely minimizes expected cost despite
  losing in both worlds.
- **Fresh local information.** With independent fair bits $q,z$, two routes
  cost $q+z$ and $3(1-z)$. Revealing the entry cost $q$ leaves the first route
  optimal for either value, with a tie at 1. Regret stays $3/4$. Revealing
  $z$ instead reduces it to zero.

## Both reports can get younger while decisions get worse

Sample each exit every four slots starting at its phase. Reports from A, B
and E take 3, 1 and 2 slots respectively. Use every report arriving by slot
11 to choose a branch at $t=12$. A branch with queue $q$ costs $2+q$ when
good and $18+q$ when bad. First take zero queues and a stationary fair sign
chain $Z$ that stays put with probability $3/4$. Let $A_t=Z_{t-3}$ and
$B_t=Z_t$. The script enumerates all $2^{16}$ sign histories from slot $-3$
through slot 12.

| Phases (A,B) | Ages | Full-history Bayes cost | Pricing each exit from its own reports |
|---|---|---:|---:|
| (3,1) | (5,3) | 13/2 | 27/2 |
| (0,2) | (4,2) | 9 | 11 |

The older B report reveals current A exactly. In the younger schedule,
B reports at $t-6$ and $t-2$ bracket $Z_{t-3}$ and screen off all earlier
evidence. When the latest B report is good, the probability A is bad is
$7/34$ or $3/10$, below B's $3/8$. A bad report reverses that ordering by
symmetry. Both schedules favor A on good B reports and B otherwise.
Separate marginal predictions always select the opposite branch.
Keeping both histories restores $13/2$, the full-information cost. Replacing
the schedule discarded a useful sample.

## Independent controls

For independent copies B and E of the same chain, enumerate all 16 phase pairs
and nine queue pairs in $\{0,1,2\}^2$. With zero queues, ages $(3,4)$ cost $19/2$ despite a lower
mean than $(2,6)$, which cost 9. Coordinatewise reductions weakly help in
every tested case. Indeed one can independently simulate older signs from
newer ones by running the reversible chains backward. Strict gain can fail.
With queues $(0,2)$, ages $(5,6)$ and $(4,5)$ both cost 10.

Plug-in substitutes reported signs for current signs and breaks ties in
favor of B. It is uniquely optimal for every report in 32
cases, optimal with some ties in 19 and suboptimal in 93. With ages $(2,6)$,
queues $(1,0)$ and both reports good it uniquely picks E. Expected scores
$(9,79/8)$ favor B. This report has probability $1/4$ and is the only
mistake, giving expected excess $7/32$.

The graph calculations agree with [DecisionPaths.lean](../../lean/Sea/DecisionPaths.lean). The claimed ordering by mean age and the claim about replacing reports in the presence of correlation both fail. These finite checks give witnesses. The general walk result has a separate proof.

## Connected nodes

- Uses [What is a complete transcript worth?](../sea/decisions.md)
- Uses [Prediction at the age of actual use](../sea/forecast.md)
- Enables [Replacing every report by a younger one always helps](younger.md)
- Enables [When every possible route pays for missing information](../proofs/posterior.md)
- Enables [When can one report simulate another?](../proofs/simulation.md)
- Enables [Independent checks of mixed reporting and reconfiguration](controller-audit.md)
- [Research index](../../INDEX.md)

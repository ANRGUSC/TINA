---
id: "sea-age-rank"
title: "Four ranks witness a strict information loss"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["oracle-age-census", "proof-age-structure"]
enables: ["proof-age-payoff", "causeway-age", "direct-tree-hard"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/AgeRank.lean", "theorems": ["Routing.AgeRank.attains", "Routing.AgeRank.upper", "Routing.AgeRank.unitStep", "Routing.AgeRank.modular_of_noPair", "Routing.AgeRank.modular_of_common", "Routing.AgeRank.extremes_of_modular", "Routing.AgeRank.extend_optimum", "Routing.AgeRank.common_iff_extremes", "Routing.AgeRank.common_iff_modular", "Routing.AgeRank.noPair_of_free", "Routing.AgeRank.free_iff_noPair", "Routing.AgeRank.free_iff_extremes", "Routing.AgeRank.held_le_live", "Routing.AgeRank.zeroLoss_iff_free", "Routing.AgeRank.zeroLoss_iff_noPair", "Routing.AgeRank.zeroLoss_iff_extremes", "Routing.AgeRank.strictLoss_iff_witness", "Routing.AgeRank.subset_rank"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H82"]
---

# Four ranks witness a strict information loss

Suppose a scheduler may serve either $a$ alone or $b,c$ together. It sees whether $a$ is live and must choose before learning about $b,c$. When $a$ is live, the four ranks for neither leaf, only $b$, only $c$ and both leaves are $1,1,1,2$. The two diagonal sums differ. Every fixed action has equal diagonal sums, so none can win on all four sets. With eight equally likely live sets, the held optimum is $8/8$ and the live optimum is $9/8$.

[AgeRank.lean](../../lean/Sea/AgeRank.lean) proves the converse for every finite label set. Write $U$ for the stale labels and $R(S)=\max_A |A\cap S|$ for the best score on live set $S$. The held rule sees $S\setminus U$. With positive mass on every live set, **the held and live values agree** exactly when

$$
R(S\cup\{i,j\})+R(S)=R(S\cup\{i\})+R(S\cup\{j\})
$$

for every distinct $i,j\in U$ and every $S$ omitting both. The background $S$ may include other stale labels. Writing the test as equality of sums preserves either sign of a mixed difference in natural-number arithmetic.

## How to find the common action

Fix a current live set $B$ disjoint from $U$. Let $P$ consist of the stale labels $i$ for which $R(B\cup\{i\})>R(B)$. Check

$$
R(B\cup P)=R(B)+|P|,\qquad R(B\cup(U\setminus P))=R(B).
$$

If both hold, **any** optimizer at $B\cup P$ works on every $B\cup T$ with $T\subseteq U$. It earns $R(B)$ on $B$ and includes every label of $P$. A competitor earns at most $R(B)$ outside $P$ and at most $|P\cap T|$ inside it. Conversely, the empty completion and all singleton completions force a common optimizer to earn $R(B)$ on $B$ and to take precisely $P$ among the stale labels. This gives both equalities.

The pair test implies these equalities by keeping each label's marginal unchanged as the other stale labels are added. Each marginal is zero or one, so summing them gives $R(B\cup T)=R(B)+|P\cap T|$. The reverse follows by applying the common action to all four sets at a fixed background.

## Scope of the Lean proof

The namespace is `Routing.AgeRank`. A `Menu` lists each label once and allows any nonempty family of actions. The file proves existence of the maximizing action and policy from bounded natural scores. For a deletion-closed family, `subset_rank` identifies hit rank with the size of a largest feasible subset. The hit formulation also allows just the maximal actions.

| Theorem | Conclusion |
| --- | --- |
| `common_iff_modular`, `common_iff_extremes` | At one observation, the common action, the rank formula and the two equalities are equivalent. |
| `extend_optimum` | Every optimizer at the positive extreme serves every completion when the two equalities hold. |
| `free_iff_noPair` | Common actions exist at all observations exactly when every stale pair passes the test. |
| `zeroLoss_iff_noPair`, `zeroLoss_iff_extremes` | Either test characterizes equality of the optimal weighted values. |
| `strictLoss_iff_witness` | A strict loss is equivalent to the existence of a pair and a background with unequal diagonal sums. |

A `Law` lists all live sets with positive integer masses, covering full-support rational laws after clearing denominators. The proof compares unnormalized totals. Positivity forces a winning rule to attain rank on each live set individually. Applying the criterion to delayed histories requires a separate support argument. If some completions have zero conditional mass, a failure on those completions alone need not cost anything.

The file imports only `Std`. From the Lean project directory, run

```sh
lake build Sea.AgeRank
lake env lean --stdin <<'LEAN'
import Sea.AgeRank
#print axioms Routing.AgeRank.zeroLoss_iff_noPair
#print axioms Routing.AgeRank.zeroLoss_iff_extremes
#print axioms Routing.AgeRank.strictLoss_iff_witness
LEAN
```

Lean 4.19.0 reports only `propext`, `Classical.choice` and `Quot.sound` for all three.

## Connected nodes

- Uses [When can one choice serve every completion?](../oracles/age-census.md)
- Uses [When dated reports determine capacity](../proofs/age-structure.md)
- Enables [An age–capacity theorem for scheduled networks with finite storage](../proofs/age-payoff.md)
- Enables [When do two stale reports cost a delivery?](../../causeways/age.md)
- Enables [Which stale reports cost throughput under interference?](../direct/tree-hard.md)
- [Research index](../../INDEX.md)

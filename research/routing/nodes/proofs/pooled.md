---
id: "proof-pooled"
title: "A second threshold for transmission efficiency"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["sea-relays", "proof-feedback"]
enables: ["oracle-search", "proof-many"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Relays.lean", "theorems": ["Relay.fresh_ratio", "Relay.lottery_bounds", "Relay.joint_cost", "Relay.joint_ratio", "Relay.lottery_joint_ratio", "Relay.fresh_lt_lottery_of_gt_capacity", "Relay.sharp_fair_ratio", "Relay.matches_fresh"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# A second threshold for transmission efficiency

Assume all $n>0$ assignments are made without any information about which
relay is blocked beyond the initial posterior. Permit private randomization
over the assignment words, with finite rational weights independent of the
hidden state. In [Relays.lean](../../lean/Sea/Relays.lean),
`Relay.joint_ratio` and `Relay.lottery_joint_ratio` give

$$\frac{\mathbb E T}{\mathbb E Y}\ \ge 2+\frac{p\{n+(n-K)^+\}}{n-p(n-2K)^+}.$$

To see why, call the number of assignments to the first-chosen relay $x$.
In the world where it is blocked there are $n$ failures and $(x-K)^+$
drops. In the other world every one of the $n-x$ packets to the second
relay occasions at least one failed attempt. Both world probabilities are
at least $p$. Thus $\mathbb E(D+F)\ge p[n+(n-K)^+]$. Use $T=2Y+D+F$
and the loss floor. The linear inequalities persist on averaging. For
$p=1/2$, assign the last $\min(K,(n-K)^+)$ packets to B and all earlier
ones to A. This attains the displayed bound.

For $p>0$ the ratio alone is strictly worse than the fresh value $2+p$
as soon as $n>K$. At $n\le K$ always choosing A matches fresh. Thus in
$K<n\le2K$ an uninformed split can match zero drops while necessarily
spending more attempts per delivery. Raw attempt totals can move the other
way. Compared with always A, fresh pays for exactly $p(n-K)^+$ additional
successful deliveries in expectation while the expected failures are equal.

## Connected nodes

- Uses [What can a sender know about the next relay?](../sea/relays.md)
- Uses [Sharp delay thresholds with arbitrary later feedback](feedback.md)
- Enables [Independent search over schedules and information sets](../oracles/search.md)
- Enables [Two exact delay thresholds with arbitrary correlated outages](many-relays.md)
- [Research index](../../INDEX.md)

---
id: "proof-flips"
title: "A causal switch can chase yesterday’s good link"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["sea-capacity"]
enables: ["oracle-search", "refuted-volatility", "proof-order"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Markov.lean", "theorems": ["Routing.Markov.mismatch_step", "Routing.Markov.total_mass", "Routing.Markov.total_delivered_pos", "Routing.Markov.failures_gap", "Routing.Markov.drops_gap", "Routing.Markov.crossover"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# A causal switch can chase yesterday’s good link

[Markov.lean](../../lean/Sea/Markov.lean) starts with a fair choice of
the sole working link. It independently changes sides each transition with
probability $q=f/(s+f)$ for nonnegative integer weights of positive sum.
Always A and a controller that flips after a failed ACK both start on A.
There is no look-ahead. Unit arrivals precede attempts. Drain at the end.

`Routing.Markov.mismatch_step` derives the reduced dynamics. The controller
chooses the previous working link, so after its first slot its error is
exactly the next flip. A fixed choice fails half the time marginally.
Write $L$ for burst length and take capacity **two**. The expected
differences (last working link minus fixed) are

$$\Delta\mathbb E F=(L-1)(q-1/2),\qquad
\Delta\mathbb E D=(L-2)(q-1/2).$$

Indeed, for the number $M$ of failures before the last slot, drops are
$M-1+\mathbf 1_{M=0}$. Both policies have the same chance of a perfect
prefix, $(1-q)^{L-2}/2$, so the correction cancels. Lean proves the
identities by weighting the entire binary tree and cancelling a common
normalizer $2(s+f)^{L-1}$. Delivery denominators are strictly positive.

`Routing.Markov.crossover` compares both expected counts and pooled cost
for every $L\ge3$. Below $1/2$ switching helps, at $1/2$ it ties, and
above $1/2$ it hurts. A controller that knows the process is antipersistent
could instead predict the opposite of the last good link. This distinction
between a signal and how it is used matters when interpreting the result.

## Connected nodes

- Uses [How a missed slot becomes a loss](../sea/capacity.md)
- Enables [Independent search over schedules and information sets](../oracles/search.md)
- Enables [Faster changes alone force a local win](../oracles/volatility.md)
- Enables [The flip threshold survives every finite buffer size](general-order.md)
- [Research index](../../INDEX.md)

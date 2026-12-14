---
id: "refuted-volatility"
title: "Faster changes alone force a local win"
state: "S3"
track: "oracle"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-flips", "oracle-search"]
enables: []
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Markov.lean", "theorems": ["Routing.Markov.crossover"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/falsify.py", "command": "python scripts/experiments/falsify.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Faster changes alone force a local win

**Refuted for the proposed general comparison.** At capacity two over
six slots with a uniformly random initial good link and deterministic
alternation, the ACK switcher averages $7/2$ drops and $16/5$ attempts
per delivery. Fixed A has $3/2$ drops and $5/3$ attempts per delivery.
At independent fair flips both tie exactly, with $49/32$ expected drops
and $239/143$ attempts per delivery. These values come from the
[enumerator](../../scripts/experiments/falsify.py). More generally
`Routing.Markov.crossover` in [Markov.lean](../../lean/Sea/Markov.lean)
proves strict reversal throughout $q>1/2$ under its assumptions.

Maximal change and maximal unpredictability are distinct. Neither example
is an execution of TinyOS. A statement about the literal protocol binaries
needs a specification, workload class, feedback discipline and definition
of dynamics. There is also a direct information obstruction. A broader
observer retaining the same live local data can choose to ignore everything
else and reproduce the local rule.

## Connected nodes

- Uses [A causal switch can chase yesterday’s good link](../proofs/flips.md)
- Uses [Independent search over schedules and information sets](search.md)
- [Research index](../../INDEX.md)

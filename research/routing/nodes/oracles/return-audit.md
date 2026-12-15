---
id: "oracle-return-audit"
title: "Independent replay of the queue price and report-age results"
state: "S8"
track: "oracle"
status: "verified"
branch_budget_remaining: null
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["causeway-return", "proof-return-flag", "proof-return-gap", "proof-return-frontier", "oracle-return", "proof-return-delay", "proof-return-rank", "proof-return-spares"]
enables: []
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/ReturnExample.lean", "theorems": ["Routing.ReturnExample.positive", "Routing.ReturnExample.roundOne", "Routing.ReturnExample.roundTwo", "Routing.ReturnExample.atPair", "Routing.ReturnExample.failedReturn", "Routing.ReturnExample.losses"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/ReturnFlag.lean", "theorems": ["Routing.ReturnFlag.Batch.sum", "Routing.ReturnFlag.silent", "Routing.ReturnFlag.advance", "Routing.ReturnFlag.extend", "Routing.ReturnFlag.Mean.sum", "Routing.ReturnFlag.constant", "Routing.ReturnFlag.floor", "Routing.ReturnFlag.trigger", "Routing.ReturnFlag.separation"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/ReturnRank.lean", "theorems": ["Routing.ReturnRank.Fresh.batch", "Routing.ReturnRank.rank", "Routing.ReturnRank.gates", "Routing.ReturnRank.extra", "Routing.ReturnRank.Batch.onSuccess", "Routing.ReturnRank.Batch.later", "Routing.ReturnRank.Batch.mismatch", "Routing.ReturnRank.Batch.loss", "Routing.ReturnRank.Pair.both", "Routing.ReturnRank.Pair.opener", "Routing.ReturnRank.Pair.inner", "Routing.ReturnRank.Pair.outer", "Routing.ReturnRank.Pair.payment", "Routing.ReturnRank.Extension.hold", "Routing.ReturnRank.Extension.signs", "Routing.ReturnRank.Extension.finite", "Routing.ReturnRank.Extension.stationary", "Routing.ReturnRank.Extension.forget"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/return_frontier.py", "command": "python scripts/experiments/return_frontier.py", "last_exit_code": 0}, {"path": "scripts/experiments/return_gap.py", "command": "python scripts/experiments/return_gap.py", "last_exit_code": 0}, {"path": "scripts/experiments/return_flag.py", "command": "python scripts/experiments/return_flag.py", "last_exit_code": 0}, {"path": "scripts/experiments/return_delay.py", "command": "python scripts/experiments/return_delay.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Independent replay of the queue price and report-age results

## Where to start

Read the [two-round example](../../causeways/return.md). A repeated successful send leaves two possible sets of current observations. The example compares both states **with two rounds remaining at each**. Using one round after spending the first would answer a different question. The [long-run argument](../proofs/return-gap.md) separately establishes which of those ambiguous states matter to an optimal policy.

## What was checked

A separate reader started with the worked example, the Lean sources and the executable files, without exploration notes. The replay covered 99 registered Python invocations and a separate build of 1,781 public Lean declarations on Lean 4.19.0. The [receipt](../../.rising-sea/verification.json) records the main run. The proof audit found zero placeholders and only `propext`, `Classical.choice` and `Quot.sound`.

* **Correlated exits.** Independent enumeration by first-use times recovered all 54 positive-depth entries of [ReturnExample](../../lean/Causeway/ReturnExample.lean). The [schedule certificates](../../scripts/experiments/return_gap.py) for two through ten slots have sixteen tight holds at each length. A separate chain on thirteen settled states recovered the ten-slot labelled point $(7809/5120,843/1024)$. The score bound implies a price shortfall of at least $1/2603$ at that floor. The lower bound is not asserted tight. The disjoint allocation of charges to arbitrary histories and the limit are written arguments.
* **Graph prices.** A full saved [certificate](../../scripts/experiments/return_frontier.py) on $AB,CD,ACE$ at eighteen slots verified all 243 marked states and seventeen edges. Changing a bias caused rejection. The rate $71/32$ costs $1025519/331215$ at ten and eighteen slots. The independent [delay calculation](../../scripts/experiments/return_delay.py) uses rational Taylor enclosures. Separate high-precision evaluations agreed with all six reported intervals, including the two unequal-to-one-half choices of the common live probability.
* **Notifications.** The [comparison](../../scripts/experiments/return_flag.py) passed supplementary tests across 150 settings with 679 floor comparisons and 900 slope comparisons, plus 62 floors in four larger settings. There were strict notification benefits at some interior floors and agreement at every endpoint. These tests check instances. The general statement uses [the stopping and comparison proofs](../proofs/return-flag.md).
* **Return after silence.** The [small-matroid census](return.md) checks both signs in finite backward recursions. [A fixed extension can fail](../friction/return-completion.md) even when an adaptive choice works. The separate replay recovered the four losses of $3/8192$. These finite tests do not settle stationary attainability outside the proved classes.

## Boundaries of the formalization

[ReturnRank](../../lean/Sea/ReturnRank.lean) proves the comparison and induction given Bellman rows, a replacement schedule and a valid pairing of the two observation trees. Its specialized arithmetic includes $q(M-2)\le1$. The [stronger theorem](../proofs/return-rank.md) constructs schedules, sometimes aligns observations from different slots, and uses an additional algebraic estimate. This construction, the [spare-count bound](../proofs/return-spares.md), optimization over prices and passage to physical time are mathematical proofs in prose. The independent review checked the rank construction, including the mismatch branch, the artificial extra observation and truncation at two or three slots. It also checked the general higher-slope comparison, including the two-slot specialization through rank eleven for fair exits.

The public artifact for a check is its script or theorem listed here and in the graph metadata. Supplementary randomized and alternative derivations describe review work. They are not extra registered experiments or assumptions in the theorems.

## Connected nodes

- Uses [Can an unchanged queue hide a reason to switch relays?](../../causeways/return.md)
- Uses [How much can perfect change notifications save on an arbitrary graph?](../proofs/return-flag.md)
- Uses [A strict gap after a silent redraw on three correlated relays](../proofs/return-gap.md)
- Uses [When a fifth relay first lowers the price on an asymmetric graph](../proofs/return-frontier.md)
- Uses [When a failed resident is worth more than a working relay](return.md)
- Uses [Adding a relay can more than double the delay needed for a joint win](../proofs/return-delay.md)
- Uses [A return theorem through rank five for fair exits](../proofs/return-rank.md)
- Uses [Exact hidden prices with few extra relays](../proofs/return-spares.md)
- [Research index](../../INDEX.md)

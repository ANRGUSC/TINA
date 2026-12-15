---
id: "oracle-tree-audit"
title: "What was checked in the local feedback cycle"
state: "S8"
track: "oracle"
status: "verified"
branch_budget_remaining: null
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["causeway-tree", "oracle-tree-oracle", "oracle-tree-remote", "oracle-tree-sweep", "oracle-tree-literature", "direct-tree-hard", "friction-tree-lag", "friction-tree-detect", "friction-tree-rate", "friction-tree-cross"]
enables: []
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tree_oracle.py", "command": "python scripts/experiments/tree_oracle.py", "last_exit_code": 0}, {"path": "scripts/experiments/tree_remote.py", "command": "python scripts/experiments/tree_remote.py", "last_exit_code": 0}, {"path": "scripts/experiments/tree_cross.py", "command": "python scripts/experiments/tree_cross.py", "last_exit_code": 0}]}
extension_hooks: []
---

# What was checked in the local feedback cycle

Run `uv run python scripts/verify.py --clean` in `research/routing`. The [receipt](../../.rising-sea/verification.json) records 1,943 audited declarations including 74 new ones, zero placeholders and the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. It records hashes of canonical JSON or the designated evidence file for 128 experiment commands. The additional 16 commands in this cycle use only the Python standard library. The [short path](../../causeways/tree.md) supplies a smaller starting point.

## Four types of evidence

| Topic | What Lean checks | What Python computes or tests | What remains a written argument |
|---|---|---|---|
| [Five examples](../../anchors/tree.md) | [TreeAnchors](../../lean/Causeway/TreeAnchors.lean) instantiates both traces and compares **given** totals | Event order, packet identities, pooled counts, terminal stocks, delay and matching of random tapes | Why the observation sets are appropriate, and what feedback is absent |
| [Lag](../proofs/tree-lag.md) | [TreeLag](../../lean/Sea/TreeLag.lean) checks the posterior table algebra, phase test, strict inequalities and conditional loss bounds on rational inputs | Exact weighted histories, including two-hop delivery and the [failed sandwich](../friction/tree-lag.md) | Conditioning, optimality through time, broadcast information and the persistent counterexample |
| [Detection](../proofs/tree-detect.md) | [TreeDetect](../../lean/Sea/TreeDetect.lean) checks finite-word correspondences, the level-two equations and Bellman inequality, finite deterministic stopping trees and the ratio of closed forms | Integer estimator classification, hitting systems, Bayes frontiers and simulator traces | Infinite-horizon minimax theorem with randomized policies, general levels and the change of measure |
| [Depth](../proofs/tree-depth.md) | No formalization | Finite timer laws, rational transforms and eight-block loop replay | Arbitrary-length line recurrence, fresh-change probabilities and tail estimates |
| [Price and throughput](../proofs/tree-cross.md) | [TreeCross](../../lean/Sea/TreeCross.lean) proves signs on rational arguments outside the stated intervals from exact integer lists. It also proves strict monotonicity under the stated coefficient ordering | Observable leaves, all coefficients, their correspondence to the Lean inputs, the plot and [second contrast](../friction/tree-cross.md) | Flag conditioning, reduction to polynomials, real-root existence and interpretation as a radio policy |
| [Silence](../proofs/tree-silence.md) | [TreeSilence](../../lean/Sea/TreeSilence.lean) and [TreeExample](../../lean/Causeway/TreeExample.lean) prove sufficient run lengths and no further opportunities at bounded occupancy | Partial windows, count limits and paired recovery cases | Probability coupling, lifetime attempt bound, positive service after repair |
| [Remote and queue-only questions](tree-remote.md) | No new Lean result on these five tests | Exact chains and filters, decision programs, graph censuses and finite checks of reductions | Receipt optimum in the scaling limit, rates, price exponents, complexity reductions and general algorithms |

The graph status **verified** records passing named artifacts. It does not turn a general claim into a machine-checked stochastic theorem. The [literature comparison](tree-literature.md) and [complexity program](../direct/tree-hard.md) remain partial. The former is a bounded source check. The latter has finite checks and written reductions, with broader classes open. The refuted nodes name the false assertions. The actual witnesses appear in their bodies.

## Independent challenges

The [local audit](tree-oracle.md) rebuilt the radio, enumerated state changes in place of posterior updates, recovered the crossover signs and found a distributional distinction hidden by identical means. It separately checked both sets of five anchors, delayed feedback, timers and detection. The [remote audit](tree-remote.md) independently computed selected path histories, tested the occupancy posterior bound, checked finite replay states and found witnesses against dropping either replay exclusion.

A reader with only the finished short path, Python tools and Lean sources built the project afresh, audited the declarations with warnings treated as errors and reproduced the example commands. A different queue-length calculation confirmed 0, 528 and 450 deliveries on the repair tape. This exposed two needed clarifications. The short path now gives the successful-window update, and identifies the deterministic repair test separately from the probabilistic lifetime bound.

The [sweep](tree-sweep.md) uses fixed paired seeds. Its optional `--full` run is outside the default receipt. We ran it separately, including 64-minute prefixes. Its normalized JSON SHA-256, using `json.dumps(data, sort_keys=True).encode()`, is `c4b55f51d4afa5e53cb6d1e4be9a858067dd83eae7a4f03ec568862dc6402143`. Seeds and policies share potential outcomes. These are reproducible finite trials, without an inference that every draw produces the same ordering.

## Scope for a systems reader

1. Both local policies hear the ACK of every data attempt they make. Local feedback does not reveal untried outcomes. The older remote and queue-only questions deliberately isolate other observations.
2. The local backlog and cost advertisements consume turns even on failure. The free all-occupancy policy in the sweep is one greedy policy. The optimum with that information can emulate local choices and serves as the upper benchmark.
3. Fixed-rate examples use independent link clocks unless specified. A common flag is a separate experiment. Where a conclusion requires a scaling limit, the linked result states the order and fixed-rate bounds.
4. Retries use a finite per-hop budget in the local runs. The occupancy scaling and fixed-buffer comparison retain compulsory retries without a cap. The unbuffered comparisons drop failures.
5. A successful local ACK stands for a successful radio transfer, even if an arrival is then discarded for lack of space. Split data and ACK loss, duplicate suppression, contention, collisions and listening energy need new experiments.
6. The [primary sources](tree-literature.md) identify direct precedents and differences from the protocols. The model does not infer unpublished testbed outcomes. Bibliographic and proof review by the authors remains appropriate before submission.

## Connected nodes

- Uses [What does a failed attempt teach the next sender?](../../causeways/tree.md)
- Uses [Independent checks on local feedback and the crossover](tree-oracle.md)
- Uses [Stress tests for delayed feedback and occupancy histories](tree-remote.md)
- Uses [When the queue stops sampling its own route](tree-sweep.md)
- Uses [What CTP, BCP and quickest detection already establish](tree-literature.md)
- Uses [Which stale reports cost throughput under interference?](../direct/tree-hard.md)
- Uses [Sufficiently old reports always bound tree deliveries from below](../friction/tree-lag.md)
- Uses [A backlog threshold stays within a constant factor of optimal](../friction/tree-detect.md)
- Uses [A fixed identification delay accounts for combined reports and receipts](../friction/tree-rate.md)
- Uses [Equal means and coherence fix both winners](../friction/tree-cross.md)
- [Research index](../../INDEX.md)

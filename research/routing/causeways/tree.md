---
id: "causeway-tree"
title: "What does a failed attempt teach the next sender?"
state: "S8"
track: "causeway"
status: "verified"
branch_budget_remaining: null
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["anchor-tree", "proof-tree-silence", "proof-tree-cross", "oracle-tree-literature"]
enables: ["oracle-tree-audit"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/TreeExample.lean", "theorems": ["Routing.TreeExample.crossing", "Routing.TreeExample.clean_block", "Routing.TreeExample.silent_exit", "Routing.TreeExample.tight_window"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "anchors/scripts/tree_anchors.py", "command": "python anchors/scripts/tree_anchors.py", "last_exit_code": 0}, {"path": "scripts/experiments/tree_silence.py", "command": "python scripts/experiments/tree_silence.py", "last_exit_code": 0}]}
extension_hooks: []
---

# What does a failed attempt teach the next sender?

Start with one packet and two receivers that can deliver it. A **tree controller** chooses the lower estimated path cost, subject to a switching margin. It hears every acknowledgement (ACK) on the link it uses. So does the **queue sender**, which also checks whether its backlog justifies an attempt. The **remote controller** of the earlier comparisons receives dated reports. Its age measures a different delay.

## Eight failures to switch

Use [example 2](../anchors/tree.md). Both path costs start at 10, in tenths of an expected transmission. A is first. Keep the same packet for up to 30 attempts. A fails and B would succeed. There are no intermediate relays, no hidden queue reports and no control transmissions on this trace. The tree controller changes parent when the saving is **strictly greater** than 15.

Count attempts $n$ and successes since the last completed window with a success. Below five attempts the cost $e$ stays put. With no successes at or beyond five attempts use
$$
 e\leftarrow\left\lfloor(9e+10n)/10\right\rfloor .
$$
Retain $n$. The next attempt can update the cost again. At $n\ge5$ with $s>0$ successes, replace $10n$ in the formula by $\lfloor 10n/s\rfloor$ and clear both counts.

| Failures | 0–4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|
| A's cost | 10 | 14 | 18 | 23 | 28 |
| Next choice | A | A | A | A | B |

All eight failures were heard immediately. The ninth attempt goes to B. Clearing after every five failures instead would still leave cost 14 on attempt nine.

## The same estimate can silence a relay

Move that estimator to a relay with one exit, a buffer of 16 packets and a known empty destination. Use the queue rule **transmit only if** $10Q>2e$, where $Q$ is its own backlog. There are no beacons *from the destination* that update this estimate. The relay may broadcast its backlog to the source, at a cost of one data turn. Neither waiting nor a packet reaching its retry cap resets the estimator.

After 15 failures from fresh counters, $e=76$. Even a full relay has only 160 on the left. Failure 16 raises $e$ to 84 and the right side to 168. **No backlog can now justify the next attempt.** More arrivals cannot help. Even perfect service would go unobserved. This conclusion holds if those attempts actually take place. The relay can stop earlier if it runs out of work or positive weight.

From any valid partially filled window with successes, at most four failures close that window. The next 16 suffice from cost 10, hence also from a larger cost. With no successes in the window, starting with more attempts can only increase the lower bound. In particular, 20 failed attempts always suffice. After one prior success at cost 10, failures 19 and 20 give costs 77 and 85. A full relay is still eligible after failure 19.

[TreeExample.lean](../lean/Causeway/TreeExample.lean) imports just [TreeSilence.lean](../lean/Sea/TreeSilence.lean). The theorems `crossing`, `clean_block`, `silent_exit` and `tight_window` check these statements, including arbitrary future occupancies bounded by 16. They reason about the specified integer update. Lean does not simulate the radio.

## From a run to a lifetime bound

If the conditional probability of failure at each actual attempt is at least $\eta>0$, supply an independent uniform number for each possible attempt, using a number below $\eta$ to force failure. Divide those numbers into blocks of 20. The first all-small block has mean index $1/\eta^{20}$. A relay cannot attempt beyond its end, even if some numbers were never used. Thus the expected total number of attempts is at most $20/\eta^{20}$, which can be enormous. This is a written probability argument. It predicts neither the time nor the likelihood of seeing the effect in a particular trial.

For a deterministic check of shutdown, put two such relays between a source and a sink. Send one offer per frame, charge each relay one broadcast every eight frames with one-frame lag, and allow 30 attempts per packet at each hop. Fail both exits for 512 frames and let all transmissions succeed thereafter for 512 frames. With retained counts the local queue sender delivers **zero**. A stops at 15 failures with 14 packets and cost 76. B stops at 16 failures with 16 packets and cost 84. Change just the handling of a window with no successes. Both rules use 50 on the fifth failure, but clearing the counters then gives **528** deliveries. The retained tree controller delivers **450**. Python counts actual deliveries by the end, without draining residents.

The middle entries of `local/retain/30`, `local/fixed/30` and `tree/retain/30` are the delivery totals. From `research/routing` run the [five examples](../anchors/scripts/tree_anchors.py) and the [shutdown check](../scripts/experiments/tree_silence.py), then check the Lean proofs.

```sh
python anchors/scripts/tree_anchors.py
python scripts/experiments/tree_silence.py
cd lean
lake build
lake env lean -DwarningAsError=true Audit/All.lean
```

The [general result](../nodes/proofs/tree-silence.md) gives sufficient buffer space for the fixed-window repair and a second remedy using occasional compulsory attempts. The [paired burst](../nodes/proofs/tree-cross.md) gives two exact crossovers where neither policy is forced to probe. These controlled experiments use FIFO queues and explicit signalling. Deployed BCP has additional sources of observations and work. The [protocol comparison](../nodes/oracles/tree-literature.md) separates those differences from the estimator effect.

## Connected nodes

- Uses [Five checks on a collection tree](../anchors/tree.md)
- Uses [When the queue sender stops learning, and how to keep it transmitting](../nodes/proofs/tree-silence.md)
- Uses [Delivery and radio price switch at different coherence times](../nodes/proofs/tree-cross.md)
- Uses [What CTP, BCP and quickest detection already establish](../nodes/oracles/tree-literature.md)
- Enables [What was checked in the local feedback cycle](../nodes/oracles/tree-audit.md)
- [Research index](../INDEX.md)

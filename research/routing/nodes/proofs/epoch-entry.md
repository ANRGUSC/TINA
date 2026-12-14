---
id: "proof-epoch-entry"
title: "From relay actions to a strict comparison of optimized losses"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-odds", "proof-queue-epochs", "proof-frozen", "anchor-epochs"]
enables: ["causeway-epochs"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/Epochs.lean", "theorems": ["Routing.Epochs.long_run", "Routing.Epochs.sender_independent", "Routing.Epochs.redraw_advantage", "Routing.Epochs.optimal_odds"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/EpochExamples.lean", "theorems": ["Routing.EpochExamples.compressed", "Routing.EpochExamples.controls", "Routing.EpochExamples.held_minima", "Routing.EpochExamples.carry", "Routing.EpochExamples.hidden", "Routing.EpochExamples.last_review", "Routing.EpochExamples.deviation", "Routing.EpochExamples.deviations", "Routing.EpochExamples.improvement_iff", "Routing.EpochExamples.endpoint"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# From relay actions to a strict comparison of optimized losses

[Epochs.lean](../../lean/Causeway/Epochs.lean) has two imports. [Recency.lean](../../lean/Sea/Recency.lean) checks the three-slot rule. [Odds.lean](../../lean/Sea/Odds.lean) supplies the optimization argument. With $E=1+n$ start from the eight-mask law of total weight 32.

1. `long_run` instantiates the sufficient strict inequality $8nr>7(c+r)$ for integer copy and redraw weights $c,r$. This grants even the first mask to the held controller.
2. `Program` allows arbitrary dependence on the initial mask when it is copied from monitoring and a constant first choice on a redraw. In each case a continuation gets the entire joint state and past. An old report calendar can be modeled by restricting which programs are allowed. Conditioning on the past before an independent initial redraw leaves its command fixed. In the copy case one can sample that past conditionally on the initial mask. A single independent seed suffices by giving separate entries to all mask cases. The past and the initial mask can be retained in the continuation through the seed and the action-mask history. This representation permits more information than actual reports if one takes the unrestricted family.
3. `sender_independent` eliminates all remote decisions from the queue-only statistic. `redraw_advantage` proves strict advantage in expectation conditional on **each** traffic flag word containing a redraw, with the initial boundary included. There is no pathwise assumption about each realization of the live set.
4. `optimal_odds` takes any nonempty index type of admissible rules, each mapping a common seed to a program. It averages over the seed, then minimizes a whole weighted sum at each of two odds $x/D<y/D$. The scaled gap strictly increases. There is no implicit choice of a distinct policy on each hidden flag word. With $D>0$ the omitted normalization at odds $x/D$ is the common seed mass times $32^E (D+x)^E$. The odds comparison keeps the common factor $D^E$ after dividing expected gaps by the copy probability to the power $E$.

The [single-crossing proof](segments.md) adds the separate argument that changes the monitoring process, treats real parameters and identifies the correct queue optimum near a zero. The combinatorial argument here keeps the seed distribution and family fixed. The packet-level controls below use [EpochExamples.lean](../../lean/Causeway/EpochExamples.lean).


## Five checks against slot replay

[EpochExamples.lean](../../lean/Causeway/EpochExamples.lean) checks the five [anchor cases](../../anchors/epochs.md) from the physical relay updates. Each change consumes one offer. Recovery runs only after traffic.

1. **Six offers.** On 64 independent mask pairs of total mass 1,024, the 27 delayed maps lose at least 2,304 weighted offers and spend at least $13/4$ attempts per delivery. Separate maps attain the two minima. The per-slot rule $g$ loses 1,216 and spends $14{,}192/4{,}928=887/308$ attempts per delivery.
2. **Storage.** With all exits blocked, holding ABA delivers two packets in 23 attempts. ABC delivers three in 26.
3. **Late reports.** Traffic masks $(3,1,0)$ and $(7,1,0)$ give identical reports at the third review but different occupied sets after CB. Pooling that report cell gives final losses $3/2$, $13/8$ and $169/96$ for A, B and C.
4. **One deviation.** With masks $(0,1,0)$, staying on B at offer four ties through offer six and saves one drop by offer nine. Summing all mask triples under the four copy and redraw cases gives a strict improvement exactly when $3(1-p)^2>256p$.
5. **Frozen exits.** With three holds, one reported-mask plan attains $21/32$ drops and $g$ attains $26/32$. The general lower bounds certify optimality in their respective classes.

## Connected nodes

- Uses [When the optimized loss gap can cross zero only once](../sea/odds.md)
- Uses [When remembering the last exit test is optimal](queue-epochs.md)
- Uses [How many offers make a frozen report useful?](frozen.md)
- Uses [What survives a third relay epoch?](../../anchors/epochs.md)
- Enables [When does local routing beat the best held route?](../../causeways/epochs.md)
- [Research index](../../INDEX.md)

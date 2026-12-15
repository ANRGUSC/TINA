---
id: "sea-age-store"
title: "Replaying a schedule from different buffer states"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 1
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-matching-queue"]
enables: ["proof-age-payoff"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/AgeStore.lean", "theorems": ["Routing.AgeStore.total_mono", "Routing.AgeStore.total_empty", "Routing.AgeStore.step_mono", "Routing.AgeStore.step_valid", "Routing.AgeStore.step_counts", "Routing.AgeStore.run_valid", "Routing.AgeStore.run_mono", "Routing.AgeStore.run_append", "Routing.AgeStore.total_change", "Routing.AgeStore.total_inc", "Routing.AgeStore.total_dec", "Routing.AgeStore.step_conserve", "Routing.AgeStore.conserve", "Routing.AgeStore.coupling", "Routing.AgeStore.empty_replay", "Routing.AgeStore.replay", "Routing.AgeStore.closed_copies", "Routing.AgeStore.cycle_replay", "Routing.AgeStore.closed_unique", "Routing.AgeStore.reward_append", "Routing.AgeStore.weighted_replay", "Routing.AgeStore.transfer_lower"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H84"]
---

# Replaying a schedule from different buffer states

With $B$ total buffer places, two feasible starting states give delivery counts within **$B$ packets for the entire common schedule**. The bound is sharp. Give a buffer of capacity $B$ exactly $B$ successful exit attempts, starting once full and once empty.

[AgeStore.lean](../../lean/Sea/AgeStore.lean) proves this result in `Routing.AgeStore`. List every buffer once in `sites`, with a nonnegative integer capacity at each site. An event attempts one injection if space is available, one transfer if the source is occupied and the destination has space, one exit if occupied, a direct source-to-sink delivery, or nothing. A failed link changes its event to idle. Direct deliveries count as both admissions and departures. A slot or epoch can be any ordered sequence of such events.

The two runs must use the same attempts and link outcomes. These may vary through time. For a policy using queue feedback, the comparison applies to replaying one realized sequence of commands. Running the policy afresh from different queues could produce different commands.

## Accounting for the initial packets

Start with componentwise ordered states $x\le y$. Write $X,Y$ for the states after any common prefix, $A_x,A_y$ for admissions and $D_x,D_y$ for deliveries. Use $|x|$ for the total number of residents.

An internal transfer made only by the smaller run requires a full destination in the larger one. The smaller destination can gain one packet without crossing its counterpart. A transfer made only by the larger run requires an empty source in the smaller one. The larger source can lose one packet without reversing the order. Injection and exit give the corresponding one-coordinate comparisons.

Thus $X\le Y$, $A_y\le A_x$ and $D_x\le D_y$. Subtracting the two conservation identities gives the exact partition in `coupling`,

$$
(D_y-D_x)+(|Y|-|X|)+(A_x-A_y)=|y|-|x|.
$$

Each term is nonnegative. Taking $x=0$ gives $0\le D_y-D_0\le |y|\le B$ in `empty_replay`. For arbitrary starts, both counts lie in the same interval $[D_0,D_0+B]$. This yields `replay` with no ordering hypothesis.

## Applying the bound to a cycle

If word $u$ returns $z$ to itself, `cycle_replay` gives

$$
\left|D_x(u^n)-nD_z(u)\right|\le B
$$

for every feasible $x$ and every $n\ge0$. Apply this with $n=B+1$ and a second fixed state $x$. Any difference of at least one packet per period would exceed the bound. Thus `closed_unique` gives $D_x(u)=D_z(u)$ even when the two fixed states cannot reach one another.

For mask $w$, resolve the same command word using that mask. Give it integer mass $m_w\ge0$ and let $M=\sum_w m_w>0$. This covers rational posteriors after clearing denominators. Write $R_z=\sum_w m_w D_{z_w}$ for the unnormalized reward. The reference state $z_w$ and the actual state $x_w$ may each depend on the mask. The theorem `reward_append` adds rewards across successive blocks with the correct intermediate states. The theorem `weighted_replay` gives $R_z\le R_x+MB$. After averaging, the error is still at most $B$.

In particular, suppose a graph argument at a reference vertex gives $pk\le q R_z+L$ for the first $k$ commands of a repeated cycle, with $q>0$. The theorem `transfer_lower` yields

$$
pk\le q R_x+L+qMB.
$$

This transfers the lower bound to any actual initial states without a path to the reference vertex. The graph must supply a word executable from every state, for example by treating blocked attempts as idle. Constructing that graph, choosing a posterior and accounting for redraws are separate steps.

## Verification

From the Lean project directory, run

```sh
lake build Sea.AgeStore
lake env lean --stdin <<'LEAN'
import Sea.AgeStore
#print axioms Routing.AgeStore.coupling
#print axioms Routing.AgeStore.empty_replay
#print axioms Routing.AgeStore.cycle_replay
#print axioms Routing.AgeStore.closed_unique
#print axioms Routing.AgeStore.weighted_replay
#print axioms Routing.AgeStore.transfer_lower
LEAN
```

The file imports only `Std`. In Lean 4.19.0 the six results depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Connected nodes

- Uses [Exactly which source rates cost three attempts on a graph?](../proofs/matching-queue.md)
- Enables [An age–capacity theorem for scheduled networks with finite storage](../proofs/age-payoff.md)
- [Research index](../../INDEX.md)

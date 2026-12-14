---
id: "proof-storage"
title: "How much storage can backpressure actually use?"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-one-queue"]
enables: ["refuted-buffer", "hybrid-recovery", "causeway-routing", "hybrid-network", "anchor-graphs"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Tandem.lean", "theorems": ["Tandem.shape", "Tandem.occupancy_step", "Tandem.pressure_score", "Tandem.tree_score", "Tandem.drops_saved", "Tandem.matched_optimal", "Tandem.effective_full_iff", "Tandem.flush_counts", "Tandem.flush_exists", "Tandem.drain_realizable", "Tandem.cheaper_iff", "Tandem.eleven_two"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Causeway/Storage.lean", "theorems": ["Tandem.both_iff", "Tandem.twenty_one"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# How much storage can backpressure actually use?

[The tandem dynamics](../../lean/Sea/Tandem.lean) have a single route
through an empty source of capacity $S$ and relay of capacity $K$, both
positive. There is one offer per slot during an $n$-slot outage of the
last hop. Admission occurs before forwarding. First-hop success gives
a MAC acknowledgment even if the receiving relay tail-drops. Each
nonempty relay can retry once per round, without success during the
outage. The tree always sends and retries. Pressure sends from source
to relay precisely when $q_S>q_R+H$ after admission. $H$ is a fixed
nonnegative integer penalty, e.g. $V\cdot\mathrm{ETX}=2$ on the good hop.
The relay's retry mask can be arbitrary.

### Occupancy and overflow

After a pressure step the invariant is $q_S\le q_R+H$ and, if $q_R>0$,
$q_R+H\le q_S+1$. Also $q_R\le(S-H)^+$. By checking the two forwarding
cases, `Tandem.occupancy_step` shows that combined occupancy increases
by one until it reaches

$$M=\min(S,K+H)+\min(K,(S-H)^+).$$

Then every further offer causes one loss. For $S\le K+H$ drops occur at
the source. For $S>K+H$ they occur at the relay. The pressure and tree
losses are $(n-M)^+$ and $(n-K)^+$ respectively. For $M\ge K$ the
difference is $\min((n-K)^+,M-K)$. Only $S=K+H$ permits using all
$S+K$ physical places in this model. The matched policy attains the
universal capacity bound for a closed outage without sink departures.

### Attempts and the common drain

Release the gate at recovery. Serve the relay, then move source packets
individually to the sink. `Tandem.flush_exists` constructs a legal schedule.
`Tandem.flush_counts` shows any complete reliable interleaving costs
$2q_S+q_R$. There are no later arrivals. This is an explicit endpoint
convention. There is no recovery detector in the theorem.

Write $Y=\min(n,M)$, $F$ for failed relay attempts, and $D_R$ for relay
rejections. Then $T_P=2Y+F+D_R$ and $T_T=2n+\min(n,K)$. Each pressure
delivery paid two successful hops. A rejected relay arrival still paid
one. If $Y>K$, then $T_P\le Y+2n$, so $T_P/Y\le1+2n/Y<1+2n/K$.
`Tandem.both_iff` in [Storage.lean](../../lean/Causeway/Storage.lean)
combines the exact drop and cost criteria. The conjunction holds exactly
when $n>K$ and $M>K$. No need to assume the relay stops retrying.

### Fair comparisons

A tree that knows and avoids a full relay, link flow control that refuses
MAC acknowledgment on overflow, a retry cap, or a common airtime budget
changes the comparison. This model shows a mechanism, without estimating
its contribution to the testbed.

## Connected nodes

- Uses [Waiting alone cannot lower losses in a single queue](one-queue.md)
- Enables [A positive differential always makes more space useful](../oracles/small-source.md)
- Enables [What wakes a held queue after interference clears?](../hybrid/recovery.md)
- Enables [When does backpressure win on both metrics?](../../causeways/routing.md)
- Enables [A paired diamond simulation with feedback on both sides](../hybrid/network.md)
- Enables [Five finite queue graphs](../../anchors/graphs.md)
- [Research index](../../INDEX.md)

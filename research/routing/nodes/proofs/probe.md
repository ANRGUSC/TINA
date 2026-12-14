---
id: "proof-probe"
title: "How many delayed exit bits prevent an overflow?"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-many", "sea-decisions"]
enables: ["direct-controller", "direct-relay-hold"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Probe.lean", "theorems": ["Relay.Markets.Probe.exit_ack", "Relay.Markets.Probe.queue_bit", "Relay.Markets.Probe.minimum_iff", "Relay.Markets.Probe.attained", "Relay.Markets.Probe.lottery_bound", "Relay.Markets.Probe.zero_iff", "Relay.Markets.Probe.both_iff", "Relay.Markets.Probe.Example.same_marginals", "Relay.Markets.Probe.Example.optimal_losses"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# How many delayed exit bits prevent an overflow?

With three unit buffers and four assignments, each exit works half the time. One delayed observation can eliminate all losses under one law and leave an unavoidable expected loss of $1/6$ under another. The difference is which pairs can fail together.

## One last decision

Use the [correlated relay model](many-relays.md) with positive capacities $K_i$ and $M=\sum_i K_i$. Relays start empty. Some exit always works, and the set of blocked exits stays fixed throughout the burst. Each assignment uses a reliable first hop, acknowledged even if the receiver then rejects the packet. Every nonempty relay has its own exit attempt in every slot. Working relays clear immediately. Blocked relays retain their packets and retry. Residents drain reliably at the end.

Commit the first $M$ assignments without useful feedback. Before assignment $M+1$ the controller receives, in order, the exit bits from the first $b$ assignments, $0\le b\le M$. It knows its own choices, the capacities and the joint law. Its final action may be any function of the observed vector. No other signal about this outage is available.

A bit records successful exit service at the **selected** relay. In this model the relay attempts its exit in that slot, even if full. It clears exactly when its exit works. The local failure counter staying unchanged in that slot, the cumulative failure counter still reading zero and the queue being empty just after service are equivalent observations here. A first-hop ACK always arrives and cannot distinguish the worlds.

The record from slot $s$ has age $M-s$ slots at the end of slot $M$. For $M=3$ a reporting delay of two slots brings the first record to the controller at the end of slot three, before the last choice. More generally a fixed delay $d$ makes $(M-d)^+$ records available by that boundary. If some arrive earlier the theorem requires the prefix already to be committed, or the records to be released together. It does not cover a controller that can change the prefix as reports arrive.

## The exact minimum

Write $B_i$ for the event that lane $i$ is blocked. For any joint law on the masks, the minimum expected number of drops is

$$D_b^*=\min_{1\le |S|\le b+1}\Pr\left(\bigcap_{i\in S} B_i\right).$$

- **Lower bound.** If any lane receives more than its capacity in the prefix, it already costs at least its marginal outage probability. A singleton is a candidate in the minimum. Otherwise the $M$ assignments use every quota exactly. Consider the last choice the controller would make if every recorded exit failed. Whenever that choice and all the tested lanes are blocked, the last packet is lost. This involves at most $b+1$ distinct lanes.
- **Attainment.** Choose a minimizing set. Reserve one member as the backup and test all the others among the first $b$ assignments. Fill all quotas exactly. Reuse any observed working lane, or choose the backup if all tests fail. Extra observations can only improve this bound. Private randomness independent of the outage cannot improve it further.

Let $\tau$ be the smallest number of lanes meeting every positive-probability live set. **Zero loss is possible exactly when $b\ge\tau-1$.** Below that threshold the comparator told a working lane after a least-risk first assignment strictly beats every delayed policy on both expected drops and pooled attempts per delivery. Indeed the first choice alone incurs at least $(M+1)\min_i\Pr(B_i)$ expected failures. Losing packets also reduces the delivery denominator. At or above the threshold a policy ties on zero drops, which refutes strict improvement on both metrics together.

## Same marginals, different decisions

| Live sets and law | No reports | One report | Two reports |
|---|---:|---:|---:|
| $\{0\},\{1,2\}$ equally likely | $1/2$ | $0$ | $0$ |
| All six nonempty proper subsets equally likely | $1/2$ | $1/6$ | $0$ |

Each lane works with probability $1/2$ in either row. In the first, if 0 fails, 1 certainly works. In the second, each distinct pair fails together in exactly one of the six worlds. A pair cannot guarantee success. Three lanes can.

[Probe.lean](../../lean/Sea/Probe.lean) derives the bits from the lane dynamics in [Markets.lean](../../lean/Sea/Markets.lean). In `Relay.Markets.Probe`, see `exit_ack`, `queue_bit`, `minimum_iff`, `attained`, `lottery_bound`, `zero_iff`, `both_iff` and `Example.optimal_losses`. The proof uses finite nonnegative integer weights and allows duplicate masks and zero weights. Divide by the positive total mass to obtain expectations. Both examples use total mass six.

## Connected nodes

- Uses [Two exact delay thresholds with arbitrary correlated outages](many-relays.md)
- Uses [What is a complete transcript worth?](../sea/decisions.md)
- Enables [One delayed observation can settle a routing decision](../direct/controller.md)
- Enables [A change in the ranking on three relay paths](../direct/relay-hold.md)
- [Research index](../../INDEX.md)

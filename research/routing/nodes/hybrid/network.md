---
id: "hybrid-network"
title: "A paired diamond simulation with feedback on both sides"
state: "S6"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-16"
depends_on: ["proof-storage", "proof-feedback", "hybrid-estimator", "proof-order", "hybrid-recovery"]
enables: ["proof-work", "open-attribution", "sea-tree-model"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/network.py", "command": "python scripts/experiments/network.py --check", "last_exit_code": 0}]}
extension_hooks: []
---

# A paired diamond simulation with feedback on both sides

**Verified here means deterministic reproduction of this finite grid.**
These are synthetic observations. The [Python simulator](../../scripts/experiments/network.py)
recomputes the [complete archive](../../scripts/experiments/network-results.json)
including all 1,728 runs, 144 pooled rows and paired comparisons. Run
`python scripts/experiments/network.py --check` from the extension root.
Omit the flag for a table. The first five columns of each paired record count
the four strict sign combinations and ties, as defined in the archive.

### Design

One source sends to A or B, which each send to a common sink. Each frame
has three serial opportunities in source, A, B order. Every queue has 16
places. A packet arrives with probability 0.95 and both first hops succeed
with probability 0.96. Receiver admission follows the MAC acknowledgment.
Failed data attempts leave the head queued indefinitely. Each seed supplies
one common set of potential outcomes on every edge, frame and policy.
No decision sees the current draw. State sequences have 50/50 occupancy,
shuffled in blocks of 1, 8 or 64 frames, or exact alternation. State-dependent
last-hop success probabilities are

| Profile | State 0, A and B | State 1, A and B |
|---|---|---|
| Complementary | .99, .02 | .02, .99 |
| Strong A | .99, .02 | .90, .99 |
| Common | .02, .02 | .99, .99 |

All local transmitters update a link's rate estimate from each attempted
data packet or independent probe, retaining 0.9 and adding 0.1 times ACK
success. ETX is the reciprocal of the rate floored at 0.2 before inversion.
The initial rate is 0.8. In about one frame out of eight, all links receive
independent probe observations after the data slots. Pre-service reports
arrive aged 0, 8 or 32 frames, with the initial report used during startup.
This avoids equating beacon age with effective information age.

- **Pressure** chooses the largest positive value of
  $(Q_i-\widehat Q_j-2\widehat{ETX}_{ij})\widehat R_{ij}$. Otherwise it waits.
- **Tree** adds the local link estimate to the reported remaining path cost.
  It reconsiders every packet and retry, switching for at least 1.5 ETX gain.
- **Zero margin** removes that parent hysteresis. **One bit** instead adds
  a half-full flag per relay to the original tree. Prefer the unflagged
  relay. With two flags set, hold. This is a diagnostic intervention.

### Selected paired outcomes

Each cell pools 12 seeds of 6,144 frames and 70,041 offers. No flush here.
Measure attempts per sink delivery within the window, including transmission
work on dropped and outstanding packets. At most 389 packets (0.556%) remain
resident across the 12 seeds in any cell. All runs satisfy generated =
delivered + source drops + two relay drop counts + residents. There are
no retry-limit losses. Ages list queue then path report age. Each policy
entry shows **tail drops as a percentage of offers / attempts per delivery**.

| Last hops | Blocks | Ages | Pressure | Tree | Paired signs out of 12 |
|---|---|---|---:|---:|---|
| Complementary | 1 | 0, 0 | 0.373% / 3.024 | 29.838% / 3.472 | Pressure both 12 |
| Complementary | 1 | 0, 32 | 0.373% / 3.024 | 30.482% / 3.479 | Pressure both 12 |
| Complementary | 64 | 0, 0 | 0.411% / 2.336 | 0.224% / 3.062 | Pressure cheaper, more drops 9 |
| Strong A | 1 | 0, 0 | 0.039% / 2.137 | 0.767% / 2.113 | Pressure fewer drops, costlier 12 |
| Strong A | 1 | 0, 32 | 0.039% / 2.137 | 0.878% / 2.116 | Pressure fewer drops, costlier 11 |
| Strong A | 1 | 32, 32 | 1.736% / 2.327 | 0.878% / 2.116 | Tree both 11 |
| Common | 8 | 0, 0 | 11.929% / 3.137 | 22.304% / 3.430 | Pressure both 12 |

Comparing complementary and strong A at block size one preserves every time
the intrinsically better relay changes. Pressure now uses the weaker-on-average
B branch 3,009 times versus 333 for the tree. The two goals separate. A
second check changes only feedback. With alternating complementary exits
and current reports, the tree spends 3.919 attempts per delivery and drops
46.069%. Removing its margin gives 3.181 and 13.304%. The one-bit tree
achieves 3.019 and 0.030%, beating pressure's 3.056 and 0.207% on both in
all 12 seeds. This variant changes both the signal and the action rule.
It does not identify the isolated value of a bit in every environment.

### Protocol boundary

The [BCP paper](https://anrg.usc.edu/www/papers/IPSN10_Moeller_Sridharan_Krishnamachari_Gnawali.pdf)
and [CTP paper](https://geometry.stanford.edu/lgl_2024/papers/gfjml-ctp-09/gfjml-ctp-09.pdf)
motivate the weight, holding rule, additive path cost and parent margin.
The grid uses a common estimator, fixed report channels and free synthetic
probes. There is no shared airtime, collision feedback, contention, loop
repair, adaptive beacon timer, floating backlog, null traffic, LIFO eviction,
4-bit estimator or TinyOS retry grouping. Do not equate data attempts with total
energy. No inference from 12 paired schedules establishes a field probability.

## Connected nodes

- Uses [How much storage can backpressure actually use?](../proofs/storage.md)
- Uses [Sharp delay thresholds with arbitrary later feedback](../proofs/feedback.md)
- Uses [Deriving a reaction lag from live link feedback](estimator.md)
- Uses [The flip threshold survives every finite buffer size](../proofs/general-order.md)
- Uses [What wakes a held queue after interference clears?](recovery.md)
- Enables [Why a lower attempt ratio can coexist with more failures](../proofs/attempts.md)
- Enables [Which mechanism explains the field advantage?](../friction/attribution.md)
- Enables [The local radio and the two forwarding rules](../sea/tree-model.md)
- [Research index](../../INDEX.md)

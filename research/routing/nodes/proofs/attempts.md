---
id: "proof-work"
title: "Why a lower attempt ratio can coexist with more failures"
state: "S7"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["hybrid-network", "hybrid-recovery"]
enables: ["open-attribution", "oracle-cold", "proof-ledger"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Hybrid/Accounting.lean", "theorems": ["Diamond.balance", "Diamond.window", "Diamond.flush", "Diamond.budget"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/endpoints.py", "command": "python scripts/experiments/endpoints.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Why a lower attempt ratio can coexist with more failures

[Accounting.lean](../../lean/Hybrid/Accounting.lean) reduces the two-hop
data-plane events to counters. Each rejected source offer, admitted offer,
acknowledged first hop, rejection after first-hop ACK, delivery or failed
attempt changes the ledger. No duplication, circulation or retry discard is
modeled. The induction `Diamond.window` gives, for an empty start,

$$T=2Y+F+D_R+Q_R.$$

Here $Y$ counts sink deliveries, $F$ counts failed attempts on either hop,
$D_R$ counts rejections **at a relay**, and $Q_R$ counts packets left in
relays. Source residents have not paid a successful hop. A common perfect
flush adds $2Q_S+Q_R$ attempts and $Q_S+Q_R$ deliveries. The resulting
overhead above two successful hops per delivery is $W=F+D_R$.

With equal offers, suppose pressure saves $d$ drops. Let $Y_T>0$ be
the tree's **post-flush** deliveries. By `Diamond.budget` pressure strictly
improves efficiency iff

$$W_P Y_T < W_T(Y_T+d).$$

Thus a mechanism can improve both metrics even when it fails more often.
The result only uses counter semantics. It is not a formal refinement proof
of the separate Python implementation.

### Why the endpoint matters

The [independent counter check](../../scripts/experiments/endpoints.py)
verifies the identities on all 1,728 archived runs and all 144 pooled rows.
At block size one and report age zero, for complementary exits, pressure
incurs 70,946 failed attempts versus 50,946. Yet it pays zero first-hop
successes on relay rejections versus 20,877 for the sticky tree. It also
delivers 69,447 versus 48,927 packets. For strong A the failure excess is
2,289, but just 533 relay rejections are avoided. The attempt ratio flips.

Of the 180 archived pooled paired contrasts, two cost rankings reverse
with the hypothetical reliable flush. For complementary exits at block
one and age zero, pressure versus the one-bit tree goes from 3.02428 vs
3.02235 to 3.01671 vs 3.01927. Another contrast illustrates why a lower
drop count need not imply higher fixed-window throughput. For common
exits at block 64 and age zero, pressure versus zero-margin tree saves
59 drops yet delivers 58 fewer because it ends with 117 more residents.

## Connected nodes

- Uses [A paired diamond simulation with feedback on both sides](../hybrid/network.md)
- Uses [What wakes a held queue after interference clears?](../hybrid/recovery.md)
- Enables [Which mechanism explains the field advantage?](../friction/attribution.md)
- Enables [Independent build and reader review](../oracles/cold-read.md)
- Enables [Account for every attempt on arbitrary directed walks](ledger.md)
- [Research index](../../INDEX.md)

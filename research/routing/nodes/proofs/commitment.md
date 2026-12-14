---
id: "proof-commitment"
title: "What mean errors imply about loss, attempts and waiting"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-capacity", "sea-forecast"]
enables: ["proof-ack", "proof-age-schedule"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Commitment.lean", "theorems": ["Commitment.drop_bounds", "Commitment.sharp_win", "Commitment.split_win", "Commitment.strict_win"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/CommitmentSharp.lean", "theorems": ["Commitment.sharp_witness", "Commitment.sharp_iff"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/CommitmentIdle.lean", "theorems": ["Commitment.idle_bound", "Commitment.idle_exact", "Commitment.idle_compare", "Commitment.delayed_test", "Commitment.mixed_test"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# What mean errors imply about loss, attempts and waiting

Even an optimal controller can spend more attempts per delivery and lose more packets when it must act on older evidence. The last opportunity needs separate treatment. A failure there costs an attempt but cannot cause a later rejection. If the controller can wait, it can avoid every failed attempt by leaving all service to the drain. In that case it delivers only the first $\min(k+1,n+1)$ offers.

## From individual slots to two strict inequalities

Use the [single queue](../sea/capacity.md) with capacity $k+1$, initially empty. Each of $n+1$ slots offers one packet **before** service. A full queue rejects the offer. Then the controller hits, fails or waits. A hit removes one packet. At the end every resident drains with one successful attempt. Charge every unsuccessful transmission, including retries. This ledger counts attempts at this queue. It excludes other hops, measurement traffic and elapsed waiting time.

In each finite world let $m$ count misses (failures plus waits) during the **first $n$** opportunities, and let $f$ count paid failures across **all $n+1$**. Drops, deliveries and attempts satisfy

$$d=(m-k)^+,\qquad y=n+1-d,\qquad t=y+f.$$

Use capitals for expectations under a common law. The Lean proofs use sums over a list whose repetitions encode integer mass. Divide by its positive length. Slot outcomes may be arbitrarily dependent. The pooled cost is $T/Y=1+F/Y$, with $Y\ge\min(k+1,n+1)>0$. Averaging individual worlds' ratios gives a different statistic.

For $n>0$ each policy obeys

$$(M-k)^+\le D\le \frac{(n-k)^+}{n}M.$$

Each world can absorb at most $k$ misses before losing packets. For the other bound the lost fraction of misses is greatest when every prefix slot misses.

Take rational bounds. Suppose the local prefix mean is at most $u$ and the remote prefix mean is at least $v$, where $0\le u,v\le n$. Suppose also that $F_L\le F_R$ and $F_R>0$. The exact condition for these summaries to force **both** $D_L<D_R$ and $T_L/Y_L<T_R/Y_R$ for all such schedules is

$$(n-k)^+ u + nk < nv.$$

The drop bounds give the first conclusion. The local delivery denominator is then larger, with at most as many paid failures. Strict positivity of remote failures rules out a cost tie at one. A convenient stronger hypothesis is that the expected number of remote paid failures in the prefix exceeds the local expected number of misses over the entire burst by more than $k$.

**Sharpness.** With rational means, concentrate local misses on all-miss prefixes, with all-hit prefixes elsewhere. Interpolate the remote count between two integers on the same linear piece of $m\mapsto(m-k)^+$. These choices attain the upper and lower drop bounds simultaneously on a common finite space. When $u\le v$, end with a local hit and a remote failure. When $u>v$, identical schedules with prefix mean $v$ and a final failure already refute strictness. These witnesses always attempt. They establish necessity given only the summaries. A specified stochastic process can constrain the distribution further.

For example take $n=4$, $k=1$ and three equiprobable worlds. Prefix counts $(4,0,0)$ locally and $(2,2,2)$ remotely give $u=4/3$ and $v=2$. Both drop one packet on average. Equality in the test is insufficient. When $n=0$ or $k\ge n$, neither policy can drop anything.

## What a controller can save by waiting

Now assume exactly one port works each slot. Starting at a known working port, each transition independently stays or flips with weights $s,f$ where $s\ge f$ and $s+f>0$. At each use the controller may see the complete state history through a fixed cutoff, and may decide whether to transmit. Independent private coins can be fixed before applying the bound. Observations correlated with later innovations require a new cutoff or a different conditional law.

At prefix slot $i$ let $d_i$ be the age at use. The minimum conditional error on an attempt is

$$q_i=\frac{1-((s-f)/(s+f))^{d_i}}{2}.$$

For any nonnegative integer prices $a$ per drop and $b$ per paid failure, every controller satisfies

$$a(D_R+k)+bF_R\ \ge\ V(a,b)=\sum_{i=1}^n\min\{a,(a+b)q_i\}.$$

On an exposed history a wait costs $a$ in the miss ledger. An attempt costs at least $(a+b)q_i$ there. Sum the conditional minima, use $M_R\le D_R+k$, and include any final paid failure. This argument allows the choice to wait to depend on all the exposed history. In particular $a=b=1$ yields $D_R+F_R\ge 2\sum_i q_i-k$.

For **capacity one** the price bound is exact if the latest sign is available and the final opportunity is distinguishable from every earlier use. Attempt the latest visible port when $(a+b)q_i\le a$, otherwise wait. Leave the final slot idle. The drain charges the last delivery either way. For larger buffers the bound may be loose.

There is also a test against the local latest-sign predictor. Write $u$ for its prefix error sum and $g$ for its full error sum. If

$$a\left(\frac{(n-k)^+}{n}u+k\right)+bg<V(a,b),$$

then every remote policy has **strictly more drops or a strictly higher pooled cost**, possibly both. To see the ratio step, set $c=a(n+1+k)-V(a,b)\ge0$ using the always-wait option. Conservation gives $aY_R\le c+bF_R$ and $aY_L>c+bF_L$. If $Y_R\ge Y_L$, cross multiplication gives $F_LY_R<F_RY_L$.

## Two checks with flip probability one quarter

- **Capacity two, five offers.** Use slots 2 through 6, with the initial sign known at slot 0. Give the remote controller the entire history through two slots ago and the local controller the previous working sign. The four prefix risks are $3/8$ remotely and $1/4$ locally. The mean-only drop test fails, and prices $(1,1)$ give equality in the waiting test. Prices $(3,5)$ give $V=12$, forcing $3D_R+5F_R\ge9$. Locally $3D_L+5F_L\le 3(3/4)+5(5/4)=17/2$. Thus no remote waiting policy can match or improve both metrics.
- **Capacity one, four offers.** Reveal just the initial sign, giving prefix ages $1,2,3$. At prices $(2,3)$ the cutoff is $2/5$. Attempt twice then wait twice. The minimum is $2D+3F=41/8$. Across mass $256$ this policy has $416$ drops, $160$ failures, $608$ deliveries and $768$ attempts. Its pooled cost is $24/19$. Always waiting would give cost one and three drops per burst.

[Commitment.lean](../../lean/Sea/Commitment.lean) proves `drop_bounds`, `sharp_win`, `split_win` and `strict_win`. [CommitmentSharp.lean](../../lean/Sea/CommitmentSharp.lean) proves `sharp_witness` and `sharp_iff` with means represented as integer numerators over a common positive denominator. [CommitmentIdle.lean](../../lean/Sea/CommitmentIdle.lean) applies the [physical schedules](../../lean/Sea/Remote.lean) in `idle_bound`, `idle_exact`, `idle_compare`, `delayed_test` and `mixed_test`. All named results are in `Commitment`.

## Connected nodes

- Uses [How a missed slot becomes a loss](../sea/capacity.md)
- Uses [Prediction at the age of actual use](../sea/forecast.md)
- Enables [Three sharp limits on optimal service with a finite buffer](ack.md)
- Enables [A mixed-age guarantee on actual packet schedules](ages.md)
- [Research index](../../INDEX.md)

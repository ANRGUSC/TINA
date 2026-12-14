---
id: "proof-many"
title: "Two exact delay thresholds with arbitrary correlated outages"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-14"
updated: "2026-12-15"
depends_on: ["proof-feedback", "proof-pooled", "oracle-graphs"]
enables: ["proof-probe"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Markets.lean", "theorems": ["Relay.Markets.lane_counts", "Relay.Markets.marginal_drops", "Relay.Markets.loss_floor", "Relay.Markets.floor_attained", "Relay.Markets.fresh_ratio", "Relay.Markets.both_iff", "Relay.Markets.pooled_iff", "Relay.Markets.one_bit_totals", "Relay.Markets.Three.thresholds", "Relay.Markets.Three.concrete_totals", "Relay.Markets.Three.one_bit_gap"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/graph_oracle.py", "command": "python scripts/experiments/graph_oracle.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Two exact delay thresholds with arbitrary correlated outages

Consider a different model with a finite menu of two-hop paths.
Relay $i$ has capacity $K_i\ge1$. A fixed hidden set of exits fails
throughout a burst. At least one works. The distribution on sets is
arbitrary with finite nonnegative integer weights of positive sum.
Write $p_i$ for the conditional marginal probability that relay $i$ is
blocked, and $p_*=\min_i p_i$. Each assignment succeeds on the first
hop, including when the relay rejects after ACK. Each relay has a
separate opportunity every slot. A blocked relay retries while nonempty,
and working relays clear immediately. Residents drain at the end.

A delayed sender must make the same $m$ assignments in all worlds.
Allow an arbitrary world-dependent suffix of $r$ assignments. Write
$n=m+r>0$. The fresh comparator takes a least-risk first choice and
then receives the identity of a live lane. This information assumption
is stronger than observing queue lengths under joint outages.

### The two thresholds

For prefix counts $x_i$, immediate expected loss is
$\sum_i p_i(x_i-K_i)^+$. The minimum over complete delayed policies is

$$\min \mathbb E[D]=p_*\left(m-\sum_i K_i\right)^+.$$

Fill to capacities, put any excess on a least-risk lane, then use a
working lane. This attains the bound. Joint outage correlations drop out
of this objective because the prefix assignments are fixed and expected
loss is additive. They still affect what one observation can reveal.

Fresh has zero losses and pooled cost $2+p_*$. With
$K_*=\max\{K_i:p_i=p_*\}$ it strictly beats **every** delayed policy

* on attempts per delivery iff $p_*>0$ and $m>K_*$,
* on both metrics iff $p_*>0$ and $m>\sum_i K_i$.

The first assignment triggers $n$ failures when its receiver is blocked.
For a strict cost gap it suffices that the first choice has excess risk,
that this lane overflows, or that an additional risky lane is tried.
Otherwise a least-risk lane can accommodate the whole prefix and match
fresh. The separate loss threshold follows from the sharp loss floor.
These proofs concern pooled expectations, with devices sharing the same
measurement convention. The first choice must be shared to use the
failure bound.

### Information that is actually sufficient

If the first lane and a fixed backup cannot both fail in any positive
weight world, a single bit after the first assignment suffices. Otherwise
the fixed-backup rule can fail. With capacities $(1,2,3)$, take exactly
one working lane with probabilities $(1,3,2)/6$. The strict cost threshold
is $m>2$ and the joint threshold is $m>6$. At $m=8$ the best delayed plan
loses one packet in expectation. At horizon three every fixed backup
either drops a packet somewhere or spends more expected failures than
the live report policy. This does not rule out other information encodings.

[Markets.lean](../../lean/Sea/Markets.lean) derives these results from
per-lane recurrences. Start with `Relay.Markets.both_iff`, `pooled_iff`,
`one_bit_totals` and `Three.thresholds`. The [independent enumeration](../../scripts/experiments/graph_oracle.py)
tests the objective, including equal marginals and distinct joint laws.

## Connected nodes

- Uses [Sharp delay thresholds with arbitrary later feedback](feedback.md)
- Uses [A second threshold for transmission efficiency](pooled.md)
- Uses [Independent enumeration of directed graphs and outage sets](../oracles/graph-checks.md)
- Enables [How many delayed exit bits prevent an overflow?](probe.md)
- [Research index](../../INDEX.md)

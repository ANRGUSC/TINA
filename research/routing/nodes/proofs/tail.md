---
id: "proof-tail-epochs"
title: "How often can the held policy catch up?"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-segments", "proof-horizon"]
enables: ["causeway-epochs", "proof-rare-law"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/tail_epochs.py", "command": "python scripts/experiments/tail_epochs.py", "last_exit_code": 0}]}
extension_hooks: []
---

# How often can the held policy catch up?

The [expected comparison](segments.md) leaves a practical question open. On a single shared run, can the held policy keep catching up? Assume an initial stationary mask and start both systems on A with empty buffers. Compare the queue recency rule and **any one** causal held controller, even one that sees the first mask and the whole past. Every decision still commits to three slots before learning a fresh mask. Count setup losses and tail drops. Let $G_e$ be cumulative held loss minus recency loss through $e$ epochs.

Write $T=9/8$, $C=2105/2048$, $\rho=81815/82944<1$. With independent redraw probability $r$ on each boundary after initialization, for any $n\ge0$ and any real $d$,

$$
 \Pr\bigl(\exists e\ge n+1\ \text{with}\ G_e\le d\bigr)
 \le \min\{1,\ C T^d(1-r+r\rho)^n\}.
$$

For example with $r=1/4$, the chance that the held policy is tied or ahead **at any point from epoch 888 on** is less than five percent. This is a conservative sufficient horizon. The [exact expected crossover](horizon.md) for those parameters is already past by the second epoch.

There is a second guarantee for more general interference. Let $N_e$ count redraws after initialization through epoch $e$, including draws that happen to repeat a mask. The environment may choose when to redraw based on all past events and even on the next committed command. Each redraw must still be an independent draw from the stated law. Then

$$
 \Pr\bigl(\exists e\ge1\ \text{with}\ N_e\ge k,\ G_e\le d\bigr)
 \le \min\{1,\ C T^d \rho^k\}.
$$

In particular 221 redraws suffice for the same five percent bound. This result permits long quiet periods, predictable change dates and bursts. It needs neither a known copy probability nor a constant one.

## A finite check and a stopping argument

Use the [joint potential](../sea/three.md) $V_e$ after epoch $e$. It adds the queue rule's blocked installed exit indicator to the held controller's unused storage on an all-dead mask. Set $G_0=V_0=0$ and let $Z_e=T^{V_e-G_e}$. On a copy $Z_e/Z_{e-1}\le1$ pointwise.

On a redraw write $i,q$ for the incoming local route and occupied set, $j$ for the held command, $x$ for the new live set and $d_C$ for local loss. The exponent of the ratio is bounded above by

$$
 d_C+\mathbf 1\{\text{new local route blocked}\}
 -\mathbf 1\{i\in q\}-2\mathbf 1\{x\ne\varnothing,\ j\notin x\}.
$$

The old credit covers a full installed queue. The held charge covers the new storage term plus two losses on a blocked selection with a working alternative. All other credits dropped from the old potential are nonnegative. The [exact computation](../../scripts/experiments/tail_epochs.py) enumerates $3\cdot8\cdot6\cdot3=432$ rows before averaging over the eight masks. The largest conditional expectation of $T$ to this exponent is $\rho$. Initially replace the last term by $-\mathbf 1\{x\ne\varnothing,\ A\notin x\}$, allowing the held controller to see the first mask. In mask order 0 to 7 the exponent upper bounds are $2,0,0,0,1,0,0,0$, giving $\mathbb E Z_1\le C$.

For a constant redraw probability, divide $Z_e$ by $(1-r+r\rho)^{e-1}$. For arbitrary redraw dates divide instead by $\rho^{N_e}$. In each case the resulting nonnegative process has conditional expected next value no greater than its current value. For the second process this is true conditional on either copy or redraw before sampling any fresh mask.

Stop the process on first reaching a chosen height $h$ or at a finite horizon, whichever comes first. Its expectation stays at most $C$ by conditioning one step at a time. The probability of reaching $h$ is thus at most $C/h$ and the inequality persists as the finite horizon increases. Since $V_e\ge0$, any event in the displays forces height at least $T^{-d}/(1-r+r\rho)^n$ or $T^{-d}/\rho^k$, respectively. This proves both claims.

The probability bounds apply separately to each fixed causal program run over time. The bounds also apply at a single prespecified horizon for a program tailored to that horizon. They make no simultaneous claim over all programs selected after seeing the trace. Neither statement requires that recency minimize mean loss.

## Connected nodes

- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Uses [Exact crossings with delayed reports and carried packets](horizon.md)
- Enables [When does local routing beat the best held route?](../../causeways/epochs.md)
- Enables [A common dead-time law and different chances of winning](rare-law.md)
- [Research index](../../INDEX.md)

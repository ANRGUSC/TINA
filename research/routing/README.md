# When does delayed routing lose to queue feedback?

A relay that fills up can teach the sender something. If it later empties, its exit just worked. When link conditions persist, the sender can use that exit again. A delayed controller may be able to predict which routes work, yet pay for repeated failures on packets already in the network.

**One finite example separates the controllers on both delivery and cost.** Require at least 0.75 deliveries per slot. Give the held controller every link report, the correct probability law and unrestricted computation. Reports are delayed by seven eighths of a mean redraw interval. Let the queue sender watch just 22 of 1,280 buffers and charge it for every observed bit, every slot.

| What is optimized | Held controller | One queue policy |
|---|---:|---:|
| Expected deliveries per slot | Best possible below 0.827 | Above 0.854 |
| Expected attempts per delivery at the floor | Best possible above 162 | Below 34 |

The held sender can meet the floor. **Give it one extra bit per epoch** saying whether at least two packets departed, and a six-route policy delivers above 0.963. That beats the maximum possible queue-only rate of 0.9375 in this example. Its two best values may come from different policies. [See the finite proof and certificate](nodes/proofs/age-joint.md). These are conservative bounds from a mathematical model. The comparison uses saturated offers, private unit buffers, persistent link failures, compulsory retries, concurrent exits and a successful final drain. Held control commits for two slots and gets no service receipts. Queue control can change every slot. The signalling charge is one attempt-equivalent per bit without consuming airtime. The result does not measure BCP or CTP, or prove a tail-drop comparison under exogenous arrivals.

[General capacity theorem](nodes/proofs/age-payoff.md) · [Four-world example](causeways/age.md) · [Delayed receipts](nodes/proofs/age-receipt.md) · [Price and delay](nodes/proofs/age-scale.md) · [Proof index](INDEX.md) · [Next questions](FRONTIER.md)

## A formula for finite buffers on directed graphs

In the main model a network mask specifies which links work. At each epoch boundary the whole mask is independently redrawn with probability $r$, otherwise it stays put. Each label's reports have their own age. The controller chooses a command for the next epoch. Commands can describe simultaneous feasible sets, particular paths, or ordered transfers through shared stores. The stores can have arbitrary finite integer capacities and packets at a store are interchangeable.

Take a fixed network, $r\to0$ and a diverging expected number of draws. For each fixed mask simulate every possible command on a copy of the network. Applying the same commands in all copies gives a finite directed graph. Each simple cycle $c$ describes a repeatable schedule with mean rate $w_c(x)$ on mask $x$. The optimal held throughput is

$$
 H=\mathbb E\left[\max_c\ \mathbb E[w_c(X)\mid\text{all delayed reports}]\right].
$$

The [proof](nodes/proofs/age-payoff.md) gives a finite algorithm, an explicit error bound and a test for strict loss. A replay from an unknown buffer state differs from replay from empty by at most the total storage over the whole word. That is why periodic schedules suffice here. The algorithm can be expensive.

**Delay costs nothing exactly when one schedule wins on every supported completion of each current observation.** A report is current in this limit if its delay is negligible compared with $1/r$. The schedule can differ between current observations. The test yields different concrete rules.

| Model | When delay costs capacity |
|---|---|
| [Matroid of simultaneous transmissions](nodes/proofs/age-structure.md) | Some minimal forbidden set contains two stale links. |
| [Any deletion-closed family](nodes/sea/age-rank.md) | Some stale pair changes each other's marginal contribution to rank on some background. Either sign matters. |
| [Two-terminal series–parallel path sweeps](nodes/proofs/age-series.md) | Some parallel composition has stale edges in two different children. |
| [General scheduled buffers](nodes/proofs/age-payoff.md) | Some group of possible masks agrees on every current bit and has no common maximizing cycle. |

The first three rows use full support. The last allows arbitrary correlation and impossible masks. The [census through six elements](nodes/oracles/age-census.md) covers 501,260,001 labelled family/split combinations. The matroid test misses 8,654,245 losses outside its domain. On matroids with independent equally reliable fresh bits, the [closed form](nodes/proofs/age-structure.md) is a weighted sum of report survivals plus a baseline. With interference, remembering changes between reports can improve service.

**One delayed aggregate signal changes the conclusion.** Let $\alpha_i$ be each report delay in mean redraw intervals. If total departures per epoch are also reported with scaled delay $\delta$, [optimal throughput](nodes/proofs/age-receipt.md) is $H((\min(\alpha_i,\delta))_i)$ on a common redraw clock. Sparse tests learn how schedules perform without identifying every link. Prompt receipts recover live throughput in the limit. An independent clock per link breaks this rule even on two paths.

## More routes can make the held sender harder to beat

Consider $d$ private two-link paths, one entry attempt per slot, and two slots per held decision. This example uses different parameters from the finite certificate above. The links are independent fair bits on each common draw. Floors on this plot allow vanishing shortfall. Let $d$ grow as $r$ shrinks. The queue sender observes occupancy without knowing whether a packet entered and exited immediately. Its [limiting rate](nodes/proofs/age-many.md) approaches one half. Live observation approaches one.

![Limiting held rates cross one half at log 3 and log 5 mean redraw intervals. At age log 4, scaled price rises from zero at a floor of 7/16 to 1/2 at a floor of 1/2.](age.svg)

If $dr\to0$, the queue rate overtakes held service at age $\log 3$. If $dr\to\infty$, many more unused stores are available and the threshold moves to $\log 5$. A packet can wait in one while the sender tries another. **The retries have a price.** With report age $\log 4$ the held sender can meet a floor of one half in the second regime, but the best price grows as $1/(2r)$. A fixed floor below the queue ceiling can be met at bounded queue price. Requiring a rate within $\varepsilon$ of that ceiling costs order $\log(1/\varepsilon)$, taking the traffic limit first.

[Growing networks and the intermediate regime](nodes/proofs/age-scale.md) · [Sharp queue price](nodes/proofs/age-log.md) · [Finite reversals, signalling and receipts](nodes/oracles/age-robust.md)

## Refresh decisions and information premiums

* [Which reports to refresh](nodes/proofs/age-refresh.md) gives a guarantee for fixed greedy refresh on matroids and a counterexample even with optimal tie breaking. On one independent draw with common success probabilities, querying one bit at a time before choosing the action makes conditional greedy exact. A fixed greedy choice on conflict graphs can lose almost the entire gain.
* [What a live mask saves](nodes/proofs/age-mask.md) gives a uniform bound at all feasible floors on matroids of private multihop routes with reliable entrances, using a conditional success floor for correlated routes. Seeing the mask in advance can be [much more valuable](nodes/friction/age-mask.md) than learning only that a redraw happened. The correlated three-relay example now has an exact premium of $173/275$ attempts per delivery at capacity.
* [Reliability misspecification](nodes/proofs/age-transfer.md) missed the required rate in 24 of 48 transfers. All misses followed optimistic reliability assumptions. Learning a policy without knowing the law remains open.

## Reproduce and assess the evidence

From `research/routing` with Lean 4.19 and Python 3.10 or later, run

```sh
python scripts/experiments/age_joint.py
python scripts/experiments/age_payoff.py
python scripts/experiments/age_receipt.py
uv run python scripts/verify.py --clean
```

The [audit](nodes/oracles/age-audit.md) lists what Lean checks, what Python enumerates and which stochastic arguments are written proofs. The [literature comparison](nodes/oracles/age-literature.md) identifies direct precedents, including the static matroid query criterion. We make no claim of priority.

[Standing targets](TARGETS.md) · [Next questions](FRONTIER.md) · [Verification receipt](.rising-sea/verification.json) · [Reusable lemmas](HOOKS.md) · [Checkpoint](.rising-sea/state.json) · [Previous cycle](cycle-nine.md)

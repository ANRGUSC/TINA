# When queue feedback beats an optimal controller with delayed reports

**What does it cost to keep delivering packets during interference?** In a model with two sources and three relays, queue feedback becomes cheaper at one report age. It takes a little more delay before a single queue policy can also outdeliver every eligible centralized policy.

[Worked example](causeways/spare.md) · [Two thresholds](nodes/proofs/spare-joint.md) · [All one-spare graphs](nodes/proofs/spare-biased.md) · [Delay law](nodes/proofs/spare-plateau.md) · [Proof index](INDEX.md)

## Two sources, three relays

Each source offers one packet per slot. Each relay holds at most one packet and retries its exit every slot until it works. The **queue sender** can coordinate from all queue occupancies and its own history, changing the matching every slot. The **held controller** gets all link reports after $a$ epochs, knows the statistics and can use any randomized history-dependent algorithm. It installs one matching per epoch. It gets no other service feedback. Both may idle. There is no extra setup charge in these results.

Any two relays can be assigned to distinct sources. Each epoch lasts three slots. At each boundary, with probability $r$, redraw the three working states as independent fair bits. Otherwise copy them. The two controllers must each deliver at least **1.25 packets per slot in expectation**. Count every first hop, rejection, successful exit, failed retry and terminal drain. Price is expected attempts divided by expected deliveries.

Measure age in units of the mean time between redraws, so $\alpha=ar$ in the limit. For example, a report ten epochs old when the mean redraw interval is 100 epochs has scaled age 0.1. The following are limiting results as $r\to0$ and the expected number of draws grows without bound.

| Scaled report age | What an optimal policy can do |
|---|---|
| Below $0.0575689362\ldots$ | The held controller meets the target more cheaply. |
| Between $0.0575689362\ldots$ and $0.0744918750\ldots$ | Queue feedback costs less at the target. No one queue policy can beat every eligible held policy on both metrics. |
| Above $0.0744918750\ldots$ and below $\log(3/2)$ | One queue policy delivers more than the fastest held policy and costs less per delivery than the cheapest eligible one. |
| Above $\log(3/2)$ | Even the best held controller falls short of the target. |

The first two thresholds mark equality of the respective benchmarks. At $\log(3/2)$ limiting held capacity equals the floor. Finite feasibility there needs a separate argument.

![At the five-quarter floor the price lines cross at 0.05757. At held capacity they cross at 0.07449. At lower floors on arbitrary matching graphs the held price reaches four at 1.30656.](spare.svg)

At **$\alpha=0.10$**, flip one coin before traffic. With probability $14/15$ always fill as many vacancies as possible, preferring the previous pair. Otherwise operate a fixed pair. This policy delivers **1.35 per slot at $83/27\approx3.0741$ attempts per delivery**. Every held policy delivers less than 1.34, and every eligible one costs more than 3.098 attempts per delivery. The [proof and rational bounds](nodes/proofs/spare-joint.md) compare against the two best held values separately. The [held policy](nodes/proofs/spare-held.md) explains why reserving a position for a recently used relay is worth the lost opportunities when reports are fresh.

## Which effects survive changes of graph?

**One extra relay.** Remove isolated relays. Let $M$ be the largest number of simultaneous first hops to distinct relays. If there are $M+1$ usable relays, let $d$ count the labels that can individually be removed without lowering $M$. Under independent redraw bits of common success probability $s$, the least queue price is $2+(1-s)/s$ through rate $sM$. Capacity is $sM+s-s^d$. Between these rates the minimum **attempts per slot** follows a straight line exactly when
$$
 b\le1+s^{-d}.
$$
For longer holds a queue sender can profitably wait in the opening slot. The [calculator](scripts/experiments/spare_frontier.py) returns every corner, an optimal schedule and the mixing probabilities for the requested floor. On three fair competing relays the transition is from nine to ten slots. At $5/4$ the optimum moves from $107/35$ to $1083/355$. The change is small. The structural result is knowing exactly when the old policy stops being optimal, even when the interference change is hidden.

**A shared clock.** A relay on a separate route can reveal that the link states were redrawn. Each fair relay monitored this way halves the chance of missing a redraw through those observations. The [price calculation](nodes/proofs/spare-side.md) shows a strict benefit even with independent link states at the instant of redraw. With biased bits, [which queue pattern recurs](nodes/proofs/spare-biased.md) matters. Separately, for two jointly matchable fair exits with correlated states, [the price at floor one half](nodes/proofs/spare-corr.md) beats three exactly when the absolute correlation exceeds $1/b$.

**An age limit on the value of information.** On any bipartite matching graph with common success probability $s$ and common delay, the optimal held price at every floor below $s^2M$ rises from $2+(1-s)/s$ to $2/s$, then stays there. With fair exits it reaches four at $\alpha\approx1.30656$. At that point delayed reports may still help deliver more packets. The [age law](nodes/proofs/spare-plateau.md) allows correlated redraws, gives mixed-age bounds and states the conditions for growing networks. The [joint crossing](nodes/proofs/spare-joint.md) applies on every one-spare graph with independent redraw bits at these low floors.

## Interpretation and verification

These theorems isolate queue feedback, stale reports and mandatory commitment. They leave out control traffic and use unit relay buffers. Aggregate delivery includes terminal recovery. A missed offer, an overflow rejection and a failed exit are different events. The comparison does not identify all losses as tail drops or prove universal dominance of BCP over CTP. The queue sender can coordinate across nodes. A deployed protocol would have to realize that information pattern.

From `research/routing` with Python 3.12 and Lean 4.19.0 run

```sh
python scripts/experiments/spare_frontier.py --graph 3 6 --slots 10 --floor 5/4
python scripts/experiments/spare_joint.py
python scripts/experiments/spare_plateau.py
uv run python scripts/verify.py --clean
```

The graph arguments, stochastic conditioning and limiting constructions are written proofs. Lean verifies finite count identities, continuation arguments, bounds and arithmetic implications under explicit hypotheses. The [independent audit](nodes/oracles/spare-audit.md), [labelled packet replay](nodes/oracles/spare-policy.md) and [verification receipt](.rising-sea/verification.json) give the scope and checks.

[Next questions](FRONTIER.md) · [Reusable lemmas](HOOKS.md) · [Research workflow](skills/rising-sea-research-engine/SKILL.md) · [Checkpoint](.rising-sea/state.json) · [Earlier work on delivery floors](cycle-six.md) · [Earlier delay results](cycle-five.md)

[Continue to the arbitrary-graph results](README.md)

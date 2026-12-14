# When do fresh queues beat an optimal routing controller?

A controller can know the entire interference law, receive reports about every exit and solve the right optimization problem. **How often can it revise the installed path, and how old is its evidence when packets actually use it?** These two constraints change the answer.

[Read the results and proofs](causeways/controller.md) · [Try a reporting schedule](nodes/direct/review.md) · [Reproduce the crossings](nodes/proofs/persistence.md) · [All results](INDEX.md) · [Next questions](FRONTIER.md)

## Two policies, three crossings

In a six-offer example, three paths have report ages of one, two and three epochs. The central controller commits to a path for three slots. A local rule can follow current relay queues each slot. **Both lose one offer whenever they switch.** At each boundary an interference pattern is copied with probability $p$ and otherwise redrawn. Every exit is up half the time across this entire family.

- **Below $p\approx0.444644$**, one simple queue rule beats every held controller on both loss and attempts per delivery.
- **Between $0.670924$ and $0.945912$**, the held controller can attain a lower cost per delivery, while queue-only control can deliver more.
- **Above $p\approx0.945912$**, a single [four-case policy](nodes/proofs/persistence.md) using the delayed reports beats every queue-only policy on both measures.

The middle crossing separates the best pooled costs. A policy can optimize that ratio by sacrificing five of six offers. The two vertical scales below therefore compare separate minima. [All three roots and the intervening cases](nodes/proofs/persistence.md) follow from polynomial bounds over the whole interval. The plotted lines connect exact evaluations.

![Separate queue and controller optima over the full persistence interval](persistence.svg)

**These thresholds are specific to the stated network and switching cost.** Loss here includes both relay rejections and offers lost during setup. The [packet ledger](nodes/direct/relay-hold.md) separates them. Making reconfiguration free can change the ranking. The next results isolate assumptions that do generalize.

## Results with wider scope

| Question | Answer and scope |
|---|---|
| Can any committed path match perfect information? | On an arbitrary directed graph with additive costs, compute a [shortest path using posterior regret costs](nodes/proofs/posterior.md) whose length is exactly the cost of missing information. A directed cut certifies strict loss. |
| How much can reach a controller in time? | The [directed control graph](nodes/sea/telemetry.md) gives an exact causal test accounting for heterogeneous clocks, message delays, processing and return commands. Correlated nearby observations can matter. |
| When is a finite queue forced to drop packets? | For a persistent two-port bottleneck, a locked action can force strict extra tail loss at $K+1$ offers. An unseen previous state alone first forces it at $K+2$. The [joint criterion](nodes/proofs/locked.md) accounts for which slots are affected. |
| Is changing the path worth it? | With a fixed charge per change and constant report age, [the first decision](nodes/proofs/review.md) depends on remaining time, regardless of how it is split into reviews. A [lost service slot](nodes/proofs/disruption.md) has a different threshold. |
| What if a controller delegates? | A [one-bit program installed once](nodes/proofs/programs-feedback.md) matches the local ACK rule on every trace in the complementary-port model. A frozen instruction can still select different next hops. |

## Reproduce

From `research/routing` use Python 3.12 and Lean 4.19.0 with Lake. The experiments use the Python standard library.

```sh
python3 scripts/review.py --flip 1/10 --fee 1 --holds 5 --ages 2
python3 scripts/review.py --flip 1/4 --fee 7/20 --holds 1,1 --clock 2,0,0,1
python3 scripts/experiments/persistence.py
python3 scripts/verify.py --clean
```

The [verification driver](scripts/verify.py) builds from source, audits [1,049 public Lean declarations](lean/Audit/All.lean), checks 24 replay commands and validates the graph. See the [receipt](.rising-sea/verification.json) and [independent review](nodes/oracles/controller-audit.md).

**Proof boundary.** Lean checks the graph, decision, queue and switching theorems, the polynomial comparison method and the bracket arithmetic. The mapping of the three-relay packet histories to the actual polynomial coefficients is an exact Python computation. The real-root existence argument uses continuity. No field trace was fitted. This work does not establish a universal performance ordering or verify a deployed protocol.

## Context and earlier results

[TINA's manuscript](https://github.com/ANRGUSC/TINA/blob/fb39d6f615e823e8fa8d620932bdaad3f6a18ab7/submissions/arxiv-v3/main-v3.tex) compares information structures for a quadratic objective. Here today's action can change tomorrow's queue and what a sender learns from it. Related work by [Ying and Shakkottai](https://users.ece.utexas.edu/~shakkott/Pubs/delayed-NSI.pdf) studies routing and scheduling with differently delayed network-state information and throughput-optimality criteria. [Su and de Veciana](https://users.ece.utexas.edu/~gustavo/papers/de%20Veciana1252677885.pdf) study source routing under uncertainty. Our comparisons concern finite bursts, timing of measurements and changes to the installed path.

- [Graph storage and admission](cycle-two.md) gives a capacity formula and a planner for finite graphs under pressure forwarding.
- [Earlier routing comparisons](cycle-one.md) cover withholding, delay, relay failures and the relation to the published BCP and CTP systems.
- [Reusable results](HOOKS.md) and the [ranked questions](FRONTIER.md) support further research.

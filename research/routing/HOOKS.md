# Reusable results

- H1. [Capacity.lean](lean/Sea/Capacity.lean), `Routing.run_append` and `Routing.run_drops_last`, allow arbitrary initial queues. Use them for a sequence of outages without an intervening drain.
- H2. [Waiting.lean](lean/Sea/Waiting.lean), `Waiting.drops_gap_le` and `Waiting.delivered_gap_le`, allow partial suppression and mistakes in predicting failures. They bound losses under arbitrary batches and service budgets.

[Research index](INDEX.md)

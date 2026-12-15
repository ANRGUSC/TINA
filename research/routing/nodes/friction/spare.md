---
id: "friction-spare"
title: "What does a redraw announcement buy after the first slot?"
state: "S5"
track: "hybrid"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["oracle-spare"]
enables: ["hybrid-spare-silent"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/spare_silent.py", "command": "python scripts/experiments/spare_silent.py", "last_exit_code": 0}]}
extension_hooks: []
---

# What does a redraw announcement buy after the first slot?

**An announcement can separate histories that must still share the
same action.** On $K_{2,3}$ take two failed residents and one known
working vacancy. Let both sources wait in the first slot. The same
two residents remain on a copy and on a fresh draw where both of
their exits fail. If the sender now uses the vacancy on the copy,
queue observations alone force it to do so on that fresh history too.

## A price test that fails with the announcement

Take independent fair exits, free changes and $b=10$. Reveal each
redraw after its opening slot. Mark labels tested since the last
draw. Test two labels in every opener, including all residents,
preferring marked labels. On a redraw test the third label in slot
two exactly when the first two results differ. After the opener
always serve every marked live label, including when the flag says
copy. This is feasible since the extra probe requires one initial
failure. The settled states after a draw have equal probabilities.

| Tested | Failed | Deliveries per copy slot | Failed exits per copy slot |
|---:|---:|---:|---:|
| 2 | 0 | $2$ | 0 |
| 3 | 1 | $2-1/b$ | 1 |
| 3 | 2 | $1-1/b$ | 2 |
| 2 | 2 | $0$ | 2 |

The opening pair is chosen before the announcement. Its fresh
outcomes have the same law for every incoming queue. Each copy
preserves the settled state. The fraction of initial and redraw
epochs is at most $1/E+r$ in expectation. Hence in the rare-redraw
limit the table gives $(y,f)=(6/5,5/4)$, with $f$ equal to attempts
per slot less twice deliveries per slot. At this rate the proposed
queue support $1+(114/91)(y-1)$ exceeds the announced policy's $f$
by $1/1820$. Any proof allowing this signal must lose that test.

## Essential friction

The same rule on $m\ge2$ sources and $m+1$ labels tests the spare
only after mixed results among the first $m$. For live probability
$s$ and $q=1-s$, all labels are tested with precisely $m$ failures
a limiting fraction $m s q^m$ of the time. The sender never tests $m+1$ failures
on the same draw. No marked live label is skipped after
the opener. Thus the announcement defeats a count of completed
searches as well as the price test.

Keeping more queue history or recording every tested label cannot
remove the information gap. Freeze the current model and budget.
For the [hidden-redraw argument](../hybrid/spare-silent.md), follow the
whole copy epoch. If every label is tested, a particular fresh
outcome forces completion. Otherwise one working label is omitted
in each of the last $b-1$ slots. The [packet replay](../../scripts/experiments/spare_silent.py)
checks the announcement example on 3,648 redraw and copy pairs,
including every opening set containing the entering residents for
$m=2,3$, $s=1/2,2/3$ and $b=2,3,10$.

## Connected nodes

- Uses [A hidden redraw changes the first corner of the one-spare boundary](../oracles/spare.md)
- Enables [A hidden redraw can force the last test](../hybrid/spare-silent.md)
- [Research index](../../INDEX.md)

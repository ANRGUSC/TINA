---
id: "proof-locked"
title: "Exactly when delays and fixed updates force a loss"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-control", "proof-ack"]
enables: ["oracle-calendar", "proof-age-schedule", "proof-disruption", "proof-reconfigure"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RemoteControl.lean", "theorems": ["Routing.Telemetry.repeat_possible", "Routing.Telemetry.repeat_honors", "Routing.Telemetry.repeat_drops", "Routing.Telemetry.joint_drops_iff", "Routing.Telemetry.joint_pooled_iff", "Routing.Telemetry.joint_win"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Calendar.lean", "theorems": ["Forecast.Calendar.closed", "Forecast.Calendar.lower", "Forecast.Calendar.legal", "Forecast.Calendar.realizes", "Forecast.Calendar.optimum", "Forecast.Calendar.two_choices"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Exactly when delays and fixed updates force a loss

Use a directed control graph with sensor timestamps, the full class of permitted encoders, reliable forwarding and commands issued before the current innovation. Use the [two-port experiment](control.md), with $0<q<1/2$ the per-slot flip probability. At slot 1 the controller knows the previous state and chooses freely. At later dates a lock requires the previous action to repeat. All other dates allow new commands.

Let $H_m$ mean at least one locked date in $2,\ldots,m$. Let $S_m$ mean some date $j$ in that same interval has no timely source allowed to reveal $Z_{j-1}$. These predicates are false for $m<2$.

**Strict advantage in expected drops** over every causal controller occurs exactly when

$$ (T\ge K+1\ \land\ H_{T-1})\quad\lor\quad(T\ge K+2\ \land\ S_{T-1}). $$

**Strict advantage in pooled attempts per delivery** over every always-active controller occurs exactly when $H_T\lor S_T$. In particular every active controller loses on both metrics whenever the drop condition holds. The drop theorem itself permits waiting, with a locked action repeating even when that action is idle.

The forward implications of the separate tests for information and locks give sufficiency. Necessity requires checking whether the two restrictions can interact when neither alone suffices. If $T\le K$, all drops vanish. Otherwise, in the remaining cases no service before the last is locked. Any graph-feasible policy can issue its penultimate command again on the last date using its own command history. That change preserves every admission. The controller can therefore achieve the same minimum drops as without the calendar. For pooled attempts there are no locks anywhere when the criterion fails, so the graph-only tie applies directly.

See [RemoteControl.lean](../../lean/Sea/RemoteControl.lean), `Routing.Telemetry.repeat_possible`, `repeat_drops`, `joint_drops_iff`, `joint_pooled_iff` and `joint_win`. For a prescribed sensor that loses information, a capacity-limited control link, or a restricted optimizer, the sufficient tests survive. The reverse implication uses the full model.

## Exact cost of holding at first overflow

Suppose $T=K+1$. Allow every prior observation through $t-1$ and require active transmissions. Among the first $K$ opportunities there are $r$ choices, counting the free initial one. The optimal expected number of drops, also the probability of one drop, is

$$q^r(1-q)^{K-r}.$$

Only the all-miss trajectory causes loss. Initially, choose the known port. After each miss the opposite port was working. An allowed change can reduce the next miss probability to $q$. Repeating a failed port gives $1-q$. On the only consequential trajectory, toggling at every allowed date implements these decisions. Even a controller given no further observations can precompute this plan. Thus the optimum survives every intermediate reporting delay and any correlation among the report times that does not change the fixed calendar or leak the current innovation.

Multiplying by $((1-q)/q)$ for every locked date gives the ratio to the ACK minimum. For $K=5$, $q=1/4$ and update slots 1 and 4, the risk is $27/1024$ instead of $1/1024$. This large relative factor corresponds to an absolute difference of $26/1024$ packets per burst.

[Calendar.lean](../../lean/Sea/Calendar.lean) proves `Forecast.Calendar.optimum` on a physical queue and `closed` for arbitrary calendars. `Honors` is syntactically required at every date. A finite plan can be extended by repeating its last action. No switching downtime is charged here.

## Connected nodes

- Uses [When a control graph forces a strict queue penalty](control.md)
- Uses [Three sharp limits on optimal service with a finite buffer](ack.md)
- Enables [Independent checks of holds, charges and forecast reversals](../oracles/calendar.md)
- Enables [A mixed-age guarantee on actual packet schedules](ages.md)
- Enables [When reconfiguration consumes a service slot](disruption.md)
- Enables [Is it worth changing routes for a single hold?](reconfigure.md)
- [Research index](../../INDEX.md)

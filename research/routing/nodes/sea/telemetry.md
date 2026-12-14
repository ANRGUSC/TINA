---
id: "sea-telemetry"
title: "Which measurements can influence this command?"
state: "S2"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-distance", "anchor-controller"]
enables: ["sea-decisions", "sea-forecast", "proof-control", "proof-visibility"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Telemetry.lean", "theorems": ["Routing.Telemetry.via_min", "Routing.Telemetry.graph_latest", "Routing.Telemetry.age_exact", "Routing.Telemetry.age_cycle", "Routing.Telemetry.age_mono", "Routing.Telemetry.freshest_iff", "Routing.Telemetry.mixed_graph", "Routing.Telemetry.mixed_ages", "Routing.Telemetry.fifo_horizons"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/Cone.lean", "theorems": ["Routing.Telemetry.common_prefix", "Routing.Telemetry.cone_iff", "Routing.Telemetry.first_time", "Routing.Telemetry.no_arrival", "Routing.Telemetry.readings_prefix"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Which measurements can influence this command?

An event at reporter $r$ in slot $s$ can affect a command used at slot $T$ only if some directed control walk to the controller $C$ has delay $d$ with

$$s+d+h+b\le T.$$

Here $h$ is the reserved computation time and $b$ the command delay from $C$ to the actuator. Arrivals at the deadline count. A zero-hop walk takes zero time. The control network may differ from the network carrying packets.

## What every causal processor must do

Put the exogenous inputs of both worlds on the same graph. Count each initial state, local reading, private coin, ACK, overheard event or proxy at the point where it first enters. A processor may use its current inputs, earlier states and all upstream states eligible under the link delays. Its state may retain the entire history. This permits adaptive messages and decisions based on silence. A command can use the entire controller history through its deadline. Any later local override would require a different model.

With strictly positive per-edge delays, **every such command agrees through $T$ in the two worlds exactly when their inputs agree throughout this backward cone**. Induct on time. Every eligible incoming state was computed earlier and its walk extends to $C$ in time. Earlier local states are in the same cone. Conversely, if one eligible input differs, a protocol can test for one of its two values at the specified node and slot, then retain and forward the resulting flag. This converse allows reliable forwarding. A fixed protocol may distinguish the worlds later or never.

The first possible distinguishing use is the minimum $s+d+h+b$ over differing inputs and walks. If the only source first differs at $s$, take its shortest distance. A correlated local sensor can move this boundary earlier. For one commitment each slot starting at zero, a boundary at $m$ forces agreement on exactly the first $m$ slots across all protocols. If no differing input can reach the controller, agreement lasts forever. These statements concern identical histories under coupled inputs. They impose no statistical independence.

## Periodic reports

Suppose a clock starts at $\phi\ge0$ and measures at $\phi+kP$ for $k\ge0$ and $P>0$. With reliable delivery on the fastest directed walks in both directions, let $D=d+h+b$. If either leg is missing or $T<\phi+D$, there is no report. Otherwise the latest timestamp $z$ and age $a$ satisfy

$$z+D\le T<z+P+D,\qquad a=T-z=D+((T-\phi-D)\bmod P).$$

Every integer age from $D$ to $D+P-1$ occurs in each cycle. For identical clocks a shorter delay weakly reduces age. Different phases can reverse the order. With unit hops, $P=4$, $T=12$, $h=0$ and $b=1$, a one-hop report at phase 3 has age 5 while a two-hop report at phase 1 has age 3.

When only the scheduled readings vary, the cone comparison is exactly equality of **all** readings at each reporter through its latest usable tick. Its latest value alone need not suffice. For clocks measuring a common process, the newest timestamp corresponds to the smallest available age. A predictor using this value alone needs a separate sufficiency argument.

A traversal $u$ slots after commitment has horizon $a+u$ for that same sample. With slot-12 ages $(5,2,2)$ and entry queues $(1,2,0)$ serving one packet per slot, exit service starts $q+1$ slots later. The horizons are $(7,5,3)$.

[Telemetry.lean](../../lean/Sea/Telemetry.lean) proves the walk, age and example results in `Routing.Telemetry`, including `via_min`, `graph_latest`, `age_exact`, `age_cycle`, `age_mono`, `freshest_iff`, `mixed_graph` and `fifo_horizons`. [Cone.lean](../../lean/Sea/Cone.lean) proves `common_prefix`, `cone_iff`, `first_time`, `no_arrival` and `readings_prefix` in the same namespace.

## Connected nodes

- Uses [Exactly how much burst traffic can a graph absorb?](../proofs/distance.md)
- Uses [Five mixed-age routing examples](../../anchors/controller.md)
- Enables [What is a complete transcript worth?](decisions.md)
- Enables [Prediction at the age of actual use](forecast.md)
- Enables [When a control graph forces a strict queue penalty](../proofs/control.md)
- Enables [Which reports are enough to reverse the ranking?](../proofs/visibility.md)
- [Research index](../../INDEX.md)

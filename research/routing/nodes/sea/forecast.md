---
id: "sea-forecast"
title: "Prediction at the age of actual use"
state: "S2"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-decisions", "sea-telemetry"]
enables: ["oracle-age", "proof-ack", "proof-commitment", "proof-reconfigure"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Forecast.lean", "theorems": ["Forecast.wrong_formula", "Forecast.horizon_exact", "Forecast.horizon_floor", "Forecast.horizon_attain", "Forecast.scaled_strict", "Forecast.risk_strict", "Forecast.fair", "Forecast.frozen", "Forecast.mixed_sealed", "Forecast.observation_floor", "Forecast.proxy_strict"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Prediction at the age of actual use

Consider a sign indicating which of two exits works. Starting at a known initial sign, each independent innovation keeps it with weight $s$ and flips it with weight $f$, $s\ge f\ge 0$, $s+f>0$. With $\rho=(s-f)/(s+f)$, this is also a model in which the sign survives each step with probability $\rho$ and otherwise is replaced by a fair draw. Resets arrive unpredictably. This allows abrupt changes and persistent outages. It is a particular temporal law.

For an action at $t$ based on the entire history through $t-d$, the minimum probability of missing service is

$$e(d)=\frac{1-\rho^d}{2}.$$

The conditional masses of an unchanged and a changed sign sum to $(s+f)^d$. Their difference starts at one and multiplies by $s-f$ per step. Predicting the most recent sign attains the floor. Choosing the other sign adds $\rho^d$, while idling misses with certainty. For $0<f<s$, every added slot strictly increases this error. Frozen signs never incur a prediction error. Independent fair signs erase all memory in one step. The persistence condition matters for negatively correlated links.

**Which age counts?** A decision made at $t$ for service at $t+u$ has horizon $d+u$ from that sample. When several measurements observe the same hidden sign, the freshest decoded sample suffices for this prediction loss if all inputs factor through that past. A more recent correlated proxy can invalidate the bound for the nominal link age. Fix independent coins before applying the result.

[Forecast.lean](../../lean/Sea/Forecast.lean) proves the parity identities, the exact excess at one date, and `Forecast.horizon_floor` on a full trajectory tree. `mixed_sealed` and `observation_floor` handle transformations of several histories. `proxy_strict` gives a strict violation when a more recent observation decodes the sign. Minimizing a count of mistakes is a different decision problem from minimizing the overflow of a finite queue.

## Connected nodes

- Uses [What is a complete transcript worth?](decisions.md)
- Uses [Which measurements can influence this command?](telemetry.md)
- Enables [Common walks, discarded samples and correlated exits](../oracles/age.md)
- Enables [Three sharp limits on optimal service with a finite buffer](../proofs/ack.md)
- Enables [What mean errors imply about loss, attempts and waiting](../proofs/commitment.md)
- Enables [Is it worth changing routes for a single hold?](../proofs/reconfigure.md)
- [Research index](../../INDEX.md)

---
id: "proof-residual"
title: "Measure the cost of refusing before queues settle"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["proof-fixed", "proof-timing", "proof-deficit"]
enables: ["causeway-graphs", "oracle-priority"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Residual.lean", "theorems": ["Pressure.Input.full_persists", "Pressure.Input.residual_balance", "Pressure.Input.residual_refined", "Pressure.Input.residual_bound", "Pressure.rank_zero_iff_full", "Pressure.residual_room", "Pressure.Input.residual_finite"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# Measure the cost of refusing before queues settle

A burst may arrive too quickly to settle between offers. Take any
internally stable start $x$ and any history of internal transfers and
$A$ accepted requests. Allow some requests to be lost or skipped.
For the set $R$ of sources with at least one skipped request, let
$A_R$ count their accepted requests. For any endpoint $y$, even
before the last transfer, the adaptive optimum on the original batch
satisfies

$$\mathrm{OPT}+A_R\le 2A+r_y(R).$$

Here $r_y(R)$ counts slots marked by at least one refused source that
remain above $y$. For stable $y$ this is the exact additional capacity
for unlimited further offers from $R$. It is zero precisely when all
these sources end full. A source refused in a stable state stays full
through later closed admissions, even if no settlement follows the
other offers.

### How much could one retry recover?

Settle from the actual endpoint without opening exits. Give each skipped
request one further chance, in the best adaptive order, and call the
maximum number of such acceptances $r$. The sharper finite bound is

$$\mathrm{OPT}\le 2A+r.$$

One can compute $r$ by applying the original deficit formula at the
new state to just the skipped multiset. This is a counterfactual
diagnostic. There is no retransmission requirement.

For the proof, put $z_S=\max(x,\max_{i\in S} E_i)$ and write
$P_S=\sum_v(y_v-z_S(v))^+$. A stable lower bound is preserved even
during the burst, hence $y\ge x$. Taking a maximum with $y$ gives the
identity $r_x(S)+P_S=A+r_y(S)$. Apply the original group upper bound
to $S$ and bound other admissions by the offered demand outside $S$.
Taking $S=R$ gives the first inequality with an extra $P_R$ on the
left. Taking the worst deficit group for the finite retry problem
gives $\mathrm{OPT}+A_S+P_S\le 2A+r$, with $A_S$ the original
admissions in that group.

See `Input.residual_balance`, `Input.residual_refined`, `residual_room`
and `Input.residual_finite` in [Residual.lean](../../lean/Sea/Residual.lean).

## Connected nodes

- Uses [Every prescribed order gets at least half the adaptive optimum](fixed-order.md)
- Uses [Deferring transfers can cost an unbounded factor](timing.md)
- Uses [The most overloaded source group certifies minimum loss](deficit.md)
- Enables [How much traffic fits during an outage?](../../causeways/graphs.md)
- Enables [Direct checks of priorities and the retry correction](../oracles/priority.md)
- [Research index](../../INDEX.md)

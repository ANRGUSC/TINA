---
id: "friction-rare"
title: "Which errors survive the rare-redraw limit?"
state: "S5"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-rare-general", "sea-rare-residual"]
enables: ["hybrid-rare", "sea-rare-reports"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RareClock.lean", "theorems": ["Routing.RareClock.deficit", "Routing.RareClock.jensen", "Routing.RareClock.harmonic", "Routing.RareClock.axes", "Routing.RareClock.grid", "Routing.RareClock.matched"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/general.py", "command": "python scripts/experiments/general.py", "last_exit_code": 0}]}
extension_hooks: []
---

# Which errors survive the rare-redraw limit?

## The essential obstacle is certifying the minimum

One discounted stage of mean length $E$ has variance $E+E^2$. Its
relative spread survives as $E$ grows. Splitting the clock into $k$
stages proves convergence for every fixed age vector, but the resulting
bound on the limiting loss gap at ages $(1,2,3)$ is
$(99/16+113/32)c/\sqrt{k}$. At $c=1/10$ this bound alone needs
$944{,}541{,}015{,}625$ stages to reach an error of $10^{-6}$ in
expected drops. A practical crossing certificate needs tighter control
of the minimum. A proposed policy supplies an upper bound. Every
competing action must also pass a lower bound through ties and across
the full interval of remaining times.

## Dividing by a rare report is incidental

Write $q=(z,u_{AB},v_A)$ for the reported masks and $m_r(q)$ for the
conditional probability of the partial reports given $z$. For
$q=(000,10,0)$ both boundaries must redraw, so
$m_r(q)=(10/32)(16/32)r^2$. A residual of order $r^2$ in a value
multiplied by $m_r$ can therefore be of order one after division.

Keep the multiplier. On functions of reports alone every action has
the same unnormalized transition $H$. Each new report
$(u,v_{AB},x_A)$ has one predecessor $(z,u_{AB},v_A)$ for each $z$,
with weight $K_r(z,u)$. Thus $\alpha(q)=\mu(z)$ satisfies
$\alpha H=\alpha$ by stationarity, and $\sum_q\alpha(q)=8$.
Bound the absolute error by its maximum over queue tables and installed
routes at each $q$. A uniform residual $\varepsilon$ increases the
$\alpha$-weighted sum of these maxima by at most $8\varepsilon$ per
epoch. This sum bounds the error in the initial expectation even when
the minimizing actions change.

## Route to S6

Removing this division uses one of three revisions. The remaining
budget is two. Retain the general convergence proof.
For $(1,2,3)$ match the last five exact backups to order $r$, then
check all actions and one witness per state on the 490-state graph.
A residual of order $r^2$ gives total error $O(r+Er^2)$, which
vanishes uniformly for bounded $c=Er$.

The [clock bound](../../lean/Sea/RareClock.lean) in `matched`
and [row sensitivity check](../../scripts/experiments/general.py)
supply the two constants in the opening estimate.

## Connected nodes

- Uses [A limiting crossover for every fixed vector of positive report ages](../proofs/rare-general.md)
- Uses [From Bellman residuals to a uniform horizon error](../sea/rare-residual.md)
- Enables [A finite error bound from all 1,470 action comparisons](../hybrid/rare.md)
- Enables [Propagating error through reports with vanishing probability](../sea/rare-reports.md)
- [Research index](../../INDEX.md)

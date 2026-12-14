---
id: "sea-lanes"
title: "When long holds favor queue observations on parallel relays"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["sea-epoch", "sea-renewal"]
enables: ["causeway-epochs", "proof-growing"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Lanes.lean", "theorems": ["Routing.Epoch.g_stay", "Routing.Epoch.g_empty", "Routing.Epoch.g_loss", "Routing.Epoch.slot_compatible", "Routing.Epoch.Compatible.pop_bound", "Routing.Epoch.pop_eq_zero_iff", "Routing.Epoch.potential_le", "Routing.Epoch.flag_le_potential", "Routing.Epoch.potential_start", "Routing.Epoch.slot_spends", "Routing.Epoch.walk_trace", "Routing.Epoch.walk_add", "Routing.Epoch.walk_compatible", "Routing.Epoch.walk_limits", "Routing.Epoch.walk_first", "Routing.Epoch.walk_spends", "Routing.Epoch.walk_dead", "Routing.Epoch.walk_redraw_flag", "Routing.Epoch.walk_redraw", "Routing.Epoch.walk_loss", "Routing.Epoch.walk_start"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/LanesRenewal.lean", "theorems": ["Routing.Lanes.faithful", "Routing.Lanes.flag_le_account", "Routing.Lanes.copy", "Routing.Lanes.onset", "Routing.Lanes.redraw", "Routing.Lanes.first", "Routing.Lanes.certificate", "Routing.Lanes.sender_play", "Routing.Lanes.total_sender", "Routing.Lanes.total_controller", "Routing.Lanes.strict", "Routing.Lanes.strict_test", "Routing.Lanes.miss_pos", "Routing.Lanes.strict_full_support", "Routing.Lanes.strict_long"], "sorry_count": 0, "axioms_checked": true}, {"path": "lean/Sea/LanesLimit.lean", "theorems": ["Routing.Lanes.stage_lower", "Routing.Lanes.outage_stage", "Routing.Lanes.outage_path", "Routing.Lanes.stage_upper", "Routing.Lanes.loss_window", "Routing.Lanes.risk_le", "Routing.Lanes.miss_fresh", "Routing.Lanes.stationary", "Routing.Lanes.miss_optimum", "Routing.Lanes.optimum_window", "Routing.Lanes.choice_floor", "Routing.Lanes.tape_replay", "Routing.Lanes.queue_loss", "Routing.Lanes.limit_estimate", "Routing.Lanes.rule_estimate", "Routing.Lanes.class_estimate", "Routing.Lanes.common_risk", "Routing.Lanes.risk_pos_iff", "Routing.Lanes.restricted_window", "Routing.Lanes.misses_invariant"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: []
---

# When long holds favor queue observations on parallel relays

The same comparison works with any number $m$ of parallel relays, any
finite integer-weighted law on exit masks and arbitrarily many epochs.
Each buffer holds one packet. A switch loses one offer. Service follows
admission and continues during setup. The sender $g$ stays on an empty
installed lane, otherwise picks the first empty lane in index order, and
stays when all lanes are full. It reads only queues and its current route.

## A stretch with one mask

Write $X$ for the live set, $q$ for the occupied set and $b$ for the
installed lane. A slot costs $g$ exactly $f=\mathbf1\{b\in q\}$ drops.
A full installed lane leads either to installation or to rejection.

After one slot $X\cap q=\varnothing$. If $X\ne\varnothing$, set
$$
H_X(q,b)=m-|X|-|q|+f.
$$
It counts the blocked lanes still empty or installed. Staying on an empty
lane leaves $H$ unchanged, even when the new packet becomes stuck.
Switching leaves one full blocked lane behind and decreases $H$ by one.
From a compatible state, **loss plus final $H$ equals initial $H$**
over any number of slots. The argument works for every empty-lane tie
choice with the same preference for staying.

From arbitrary incoming queues the first slot costs $f$ and leaves
$H\le m-|X|$. Thus a whole nonempty stretch loses at most
$m-|X|+f\le m$ offers, regardless of length or how many epoch boundaries
it crosses. Starting empty saves the extra unit. When $X=\varnothing$,
any $k$ slots lose exactly $k+|q|-|q'|$ offers by storage balance.

Lean in [Lanes.lean](../../lean/Sea/Lanes.lean), namespace **Routing.Epoch**, proves
`g_loss`, `slot_spends`, `walk_trace`, `walk_add`, `walk_spends`,
`walk_redraw_flag`, `walk_loss`, `walk_start` and `walk_dead`.

## A finite-horizon test

Start both systems empty on the same route. The held controller observes
the first mask. Later it may use both complete states, every previous mask
and every previous action, then commits to one route for $L\ge2$ slots
before learning the next innovation. This includes controllers with
positive report delays. Let $E=1+t$ be the number of epochs. The first
mask has law $w_X/W$, where $W=\sum_X w_X>0$. Each boundary copies the
last mask with probability $c/(c+r)$ and otherwise redraws from the same
law, including the possibility of drawing the old value. Take $c+r>0$.

Define
$$
u_a(X)=\mathbf1\{X\ne\varnothing,\ a\notin X\},\quad
M_a=\sum_X w_Xu_a(X),\qquad B=\sum_X w_X(m-|X|).
$$

The following **sufficient** test makes $g$ strictly better in expected
drops than every held controller, including independent random mixtures.

$$
(c+r+tr)B < tr(L-1)M_a\qquad\text{for every lane }a.
$$

At any positive redraw rate this holds for sufficiently large $L$ as
soon as each lane can fail while some other lane works. This property
holds under full support when $m\ge2$. It allows arbitrary dependence
across exits and positive probability of total outage. With integer
weights and full support, $L\ge2+(c+r+1)B$ suffices simultaneously
for every $t\ge1$. The displayed test typically gives a smaller threshold.

For the original three-lane law, $W=32$, $B=48$, and each $M_a=15$.
With independent redraws the test gives a win for two epochs at $L=8$,
or six epochs at $L=5$. These hold lengths need not be minimal.

## Why total outage does not spoil the comparison

Write $z$ for the held controller's occupied set. At the end of an epoch
use the joint potential $V=H_X$ on a nonempty live set and
$V=m-|z|+1$ on total outage. In both cases $V\ge f$. Let $d_g,d_R$
be one epoch's drops.

* A copy satisfies $d_g+V'\le d_R+V$. On a nonempty mask this follows
  from exact spending of $H$. On total outage, $d_g\le L$ and
  $d_R=L+|z|-|z'|$.
* Any new mask satisfies
  $d_g+V'+(L-1)u_a(X)\le d_R+(m-|X|)+f$.
  On a nonempty mask the sender's stretch bound pays for $d_g+H'$,
  and choosing a blocked lane costs the held controller at least $L-1$.
  On total outage $d_g+1\le L+f$ since an empty installed lane accepts
  the first offer. Apply the controller's storage identity again.
* At initialization $f=0$. Subsequently use $f\le V$ before averaging
  the redraw inequality for each fixed action. Averaging over the copy
  and redraw branches, then summing, gives
  $$
  \mathbb E[D_R-D_g]\ge
    \frac{tr}{(c+r)W}\big((L-1)\min_a M_a-B\big)-\frac{B}{W}
  $$
  whenever the bracket is nonnegative. The final potential is nonnegative.

Lean in [LanesRenewal.lean](../../lean/Sea/LanesRenewal.lean), namespace **Routing.Lanes**, proves
`flag_le_account`, `copy`, `onset`, `redraw`, `first`, `certificate`,
`total_sender`, `total_controller`, `strict`, `strict_test`, `miss_pos`,
`strict_full_support` and `strict_long`. The two total identities match
the weighted costs to cumulative slot-level drops on the same masks.
The generic renewal certificate extends the bound to independent mixtures.
The controller can see the first mask even if actual reports arrive later.
No attempt-cost or queue-policy optimality claim is needed.

## The exact leading term for long holds

Now optimize over held controllers that see the **current first mask**
and the **complete past** at every later decision. Let $R^*$ be their
minimum expected drops. Let $Y$ be the expected drops of $g$, or the
minimum over any class of slotwise rules containing $g$. With
$p=c/(c+r)$ put

$$
\rho=\sum_X \frac{w_X}{W}
 \min_a\left[p\,u_a(X)+(1-p)\frac{M_a}{W}\right].
$$

For every $E\ge1$ and $L\ge2$ the finite estimate is

$$
\boxed{\left|\frac{R^*-Y}{LE}-\frac{E-1}{E}\rho\right|
       \le \frac{m}{L}.}
$$

This identifies the gap per offer as $L$ grows, uniformly in the
horizon and persistence. If the horizon also grows, the gap tends to
$\rho$ at fixed persistence. For a controller that sees fewer or older
reports, the lower bound on the gap survives. The upper bound uses
the extra information.

### The number of misses determines the leading term

Call $u_a(X)=1$ a miss. A controller can avoid a miss on the first mask.
At a later boundary, given previous mask $X$, the expression inside the
minimum is the conditional probability of a miss. The action has no
effect on future mask laws. Choosing a minimizer at each boundary
attains the least possible total expected count. Since the first law is
stationary, that count is $(E-1)\rho$. The minimizing choice need not
minimize finite-$L$ packet loss.

For a fixed held policy let $U$ be its expected number of misses, $D$
its expected drops, and $G$ the expected drops under $g$. Let $F$ be
the expected sum of $(L-m)_+$ over all-dead epochs. Any local action
sequence costs at least $F$, since only $m$ packets can fit on a total
outage. Thus $F\le Y\le G$. The following two inequalities hold for
every held policy.

$$
G+LU\le D+mE,\qquad D\le F+LU+mE.
$$

For the first, use the one-epoch redraw bound on every mask, including
copies. Replace $(L-1)u_a(X)$ by $Lu_a(X)$ at the cost of one extra
unit on misses. This works because $(m-|X|)+u_a(X)\le m$. Sum using
$f\le V$ after the first epoch. For the second, a held live selection
loses at most one, a miss loses at most $L$, and a total outage loses
at most $(L-m)_++m$. Apply the first inequality to a loss optimizer
and the second to a miss optimizer. Both inequalities survive independent
mixtures. No uniqueness or eventual stability of either optimizer is
required.

### Which laws give a positive limiting gap?

For $E\ge2$ the coefficient is strictly positive **if and only if**
$p<1$ and $M_a>0$ for every lane. If some lane has $M_a=0$, installing
it at every epoch avoids all misses with probability one. If $p=1$,
one can always match the known mask. Conversely, a positive redraw
rate gives every action conditional miss probability at least
$(1-p)\min_a M_a/W$.

When all $M_a$ are equal to $M$, pick a lane live on the previous mask
whenever one exists. Then $\rho=(1-p)M/W$ exactly. In the original
three-lane law the gap per offer is within $3/L$ of
$\frac{E-1}{E}(1-p)\frac{15}{32}$.

### Formal statement and normalization

[LanesLimit.lean](../../lean/Sea/LanesLimit.lean) uses namespace **Routing.Lanes**.
The theorems `outage_path` and `choice_floor` allow arbitrary slot
choices, even depending on the whole future mask sequence.
`tape_replay` and `queue_loss` realize $g$ in the same space.
`loss_window` compares drops and misses.
`stationary` and `miss_optimum` give the exact minimum miss total.
`optimum_window`, `limit_estimate`, `rule_estimate` and `class_estimate`
give the finite two-sided bound, including for any class whose best
member performs at least as well as $g$. The theorem does not require
formalizing a particular queue policy class.
`risk_pos_iff` and `common_risk` give the support and symmetry results.

For $t=E-1$, put $Q=W(c+r)$ and
$J=\sum_X w_X\min_a(cW u_a(X)+rM_a)$.
The integer form uses mask mass $WQ^t$, miss term $tQ^{t-1}J$ (zero
when $t=0$) and allowance $WQ^t Em$. Divide the two physical bounds by
$WQ^t LE$ and use $\rho=J/(WQ)$.

## Restricted held information

Choose any nonempty family $\mathcal H$ of admissible held plans. Let
$R_{\mathcal H}$ be their minimum expected drops and $U_{\mathcal H}$
their minimum expected number of misses. The two minimizing plans may
differ. Applying the two physical bounds to these plans gives

$$
\left|\frac{R_{\mathcal H}-Y}{LE}-\frac{U_{\mathcal H}}E\right|
\le \frac{m}{L}.
$$

This finite statement also covers restricted observation rules and
families varying with $L$. For a fixed family of maps from mask and
action histories to actions, with no additional physical inputs and
report delays fixed in epochs, the misses are independent of $L$.
Then $U_{\mathcal H}/E$ is the exact limiting gap per offer.
[LanesLimit.lean](../../lean/Sea/LanesLimit.lean) proves these claims in
`Routing.Lanes.restricted_window` and `Routing.Lanes.misses_invariant`.

For example, when the allowed plans comprise all maps of exogenous
report histories, let $Z_e$ include all reports available before the
decision in epoch $e$. Assume reports do not depend on actions. An
elementary way to compute this leading term is
$$
U_{\mathcal H}=\sum_{e=1}^E\sum_z
    \min_a\Pr(Z_e=z,\ X_e\ne\varnothing,\ a\notin X_e).
$$
For each possible report history choose the minimizing action. This
does not affect any future report law, so the choices attain every
cell minimum together. This last cell formula is a paper corollary.
It does not require giving the controller the first mask. If monitoring
precedes traffic, include the monitoring randomness in the joint law
when forming each cell.

## Connected nodes

- Uses [What one held relay command costs](epoch.md)
- Uses [One copy inequality and one redraw inequality control every horizon](renewal.md)
- Enables [When does local routing beat the best held route?](../../causeways/epochs.md)
- Enables [How the crossing moves when reporting delays grow with the horizon](../proofs/growing.md)
- [Research index](../../INDEX.md)

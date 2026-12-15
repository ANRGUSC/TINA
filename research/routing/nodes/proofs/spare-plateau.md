---
id: "proof-spare-plateau"
title: "At a finite report age, stale information stops saving transmissions"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-spare-held", "proof-aged-graph", "proof-matching-held", "proof-spare-circuits"]
enables: ["causeway-spare", "proof-spare-joint", "proof-multi-cross"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/SparePlateau.lean", "theorems": ["Routing.SparePlateau.increments", "Routing.SparePlateau.strongDiff", "Routing.SparePlateau.strongProbe", "Routing.SparePlateau.step", "Routing.SparePlateau.tight", "Routing.SparePlateau.telescope", "Routing.SparePlateau.determinant", "Routing.SparePlateau.scale", "Routing.SparePlateau.combine", "Routing.SparePlateau.premium", "Routing.SparePlateau.plateau", "Routing.SparePlateau.fixed", "Routing.SparePlateau.reservations", "Routing.SparePlateau.rank"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/spare_plateau.py", "command": "python scripts/experiments/spare_plateau.py", "last_exit_code": 0}]}
extension_hooks: ["H70"]
---

# At a finite report age, stale information stops saving transmissions

Use the [held matching controller](matching-held.md) on **any fixed finite bipartite graph** of maximum matching size $M\ge1$. One decision per epoch of $b\ge2$ slots, no setup, arbitrary idling by omitting edges from the matching, no feedback beyond dated reports. Held edges attempt every slot, even when rejected. Unit relay buffers always retry. A common redraw replaces the entire live set $X$ by an independent sample from any fixed law with the **same** marginal $s\in(0,1)$ for each relay. Exits can be arbitrarily correlated within one draw. Write $q=1-s$, $\overline M=\mathbb E M(X)$ for the mean live matching rank, and $C=2+q/s$.

As before, $r\to0$, $Er\to\infty$. Ages are fixed positive integers within a run. First take common age $a$ epochs with $ar\to\alpha$. Denote expected deliveries per slot by $y$ and attempts per slot by $t$. For finite $\alpha$ put
$$
 z=e^{-\alpha},\qquad \beta=s+qz,\qquad
 J_s(\alpha)=\frac q2\left(e^\alpha-1+\int_0^\alpha e^{(1-2s)x}\,dx\right).
$$

**Theorem.** At every positive limiting rate, every such controller satisfies
$$
 \liminf \frac{t}{y}\ \ge\
 P_s(\alpha)=\frac2s-\frac qs\,\frac{z}{\beta}\big(1-J_s(\alpha)\big)_+ .
$$
Use $P_s(\infty)=2/s$. The lower bound holds even with different report ages, taking $\alpha$ from the **youngest** report. It is exact for common ages under the following sufficient conditions on the required rate $\rho>0$.

* If $J_s(\alpha)<1$, it is exact whenever
$$
 \rho<\beta\max\left\{sM,\frac{\overline M}{1+(q/s)(1-e^{-s\alpha})}\right\}.
$$
* If $J_s(\alpha)\ge1$ or $\alpha=\infty$, it is exact through $\rho=sM$ with a limiting floor. For strict interior floors the finite optima converge. The fixed matching meets the actual finite floor even at the boundary.

In particular **all common ages** are solved for $\rho<s^2 M$. The optimal price starts at $C$, increases strictly until the unique root $J_s(\alpha_c)=1$, then stays at $2/s$. Both $z/\beta$ and $1-J_s$ strictly decrease before the root. For fair exits $e^{\alpha_c}+\alpha_c=5$, giving $1.306558641<\alpha_c<1.306558642$. This is an efficiency threshold. The [capacity gain](aged-graph.md) is still $e^{-\alpha_c}(\overline M-sM)$ there, strictly positive whenever observing the live set improves the matching. A report can still help deliver more traffic after it stops saving transmissions.

## A charge for returning to a relay

Grant every report through epoch $n-a$ when deciding in epoch $n$, with $a$ the minimum age. This includes every admissible mixed-age history. Write $p=1-r$, $u=1-rs$, $d=a-1$, $z_r=p^a$, $\beta_r=s+qz_r$ and $\gamma_r=s(1-z_r)$. Let $U_1,U_0$ be expected numbers used per epoch on live and dead reports, averaged across the run. Let $\overline B$ sum the mean occurrences of using an empty relay on a copy of its failed exit. The [occupancy identity](matching-held.md) gives, uniformly in the policy,
$$
 y=\beta_r U_1+\gamma_r U_0+O(r+1/E),\qquad
 t-Cy=U_1+U_0-y+\frac{\overline B}{rs}+O(r+1/(Er)).
$$
Indeed, actual admissions differ from selected live opportunities by at most one gain and one loss per constant stretch per relay. Selecting at epoch start when empty differs from its per-slot admission rate only on these changes. The expected rejections equal $U_1+U_0-y$ exactly. A relay is occupied at epoch end exactly when it made $b$ failed attempts during the epoch, giving the failed-exit term by summing occupancy balance. The constants are independent of ages.

For one label let $x$ be its reported bit and $i$ the number of preceding consecutive idle epochs capped at $d$, taking $d$ before any use. As in the [fair calculation](spare-held.md), conditional on all dated reports and the tape the copied-empty-failure charge on use is at least $pD_x(i)$, where
$$
 D_x(i)=q+(s-x)p^d-u^i\big(q+(s-x)p^{d-i}\big),\qquad 0\le i\le d.
$$
Indeed the first two terms give the chance it was blocked immediately before this epoch. Subtract the chance of a full buffer, which for $i<d$ equals the chance it was blocked at last use and stayed blocked for $i$ epochs. At $i=d$ this is bounded above by $(1-x)u^d$. Equality holds in the charge on every live report. The calculation needs the joint redraw to be independent of the past, and only the one-bit marginal after the last reported date.

Extend $D_x$ constantly beyond $d$. Let $L$ have geometric law with success probability $rs$ on $\{1,2,\ldots\}$. Take $F_1=D_1$, $F_0(i)=\mathbb E D_1(i+L)$ and $V_r=F_0(0)$. For $i<d$,
$$
 \Delta D_1(i)=q r u^i(s+q p^{d-i-1}),\qquad
 \Delta D_0(i)=s q r u^i(1-p^{d-i-1}).
$$
Both vanish past the cap. Thus $u\Delta D_0(i)=u\Delta D_0(i+1)+rs\Delta D_1(i+1)$, including the last index. Since $F_0(i)=uF_0(i+1)+rsD_1(i+1)$, backward induction yields $\Delta F_0(i)\le u\Delta D_0(i)$ and $F_0(i)-V_r\le uD_0(i)$.

Add expected change in $F$ to $D_x(i)$ for a use, or to zero for a wait. A live use leaves $rq V_r$ exactly. A dead use leaves at least $-rs V_r$ by the last inequality. Waiting on dead costs zero by the recursion. Waiting on live has nonnegative drift because $F_0\ge F_1$ and $F_1$ increases, with equality at the cap. The next report in this calculation is the next dated bit, whose transition uses a fresh flag independent of the dated past. Sum across epochs and labels. Potentials are bounded and the endpoint error after division is $O(1/(Er))$. Therefore
$$
 \frac{\overline B}{rs}\ge pV_r\left(\frac qs U_1-U_0\right)-O(1/(Er)).
$$
Since the left side is nonnegative, this also holds with $c=\min(pV_r,z_r)$ replacing $pV_r$, regardless of the sign in parentheses. The two excess cost coefficients are
$$
 A=1-\beta_r+(q/s)c,\qquad B=1-\gamma_r-c,\qquad
 \beta_r B-\gamma_r A=z_r-c\ge0 .
$$
The cheapest coefficient per delivery is $A/\beta_r=(q/s)(1-(z_r-c)/\beta_r)$.

For finite scaled age, sum the increments against $\Pr(L>i)=u^i$. This gives
$$
 V_r=qr\sum_{i=0}^{d-1}u^{2i}(s+q p^{d-i-1})
 \ \longrightarrow\ q\int_0^\alpha e^{-2sx}(s+q e^{x-\alpha})\,dx
 =z J_s(\alpha).
$$
The limit is a Riemann sum since $rd\to\alpha$ and the logarithmic errors in the powers are uniformly $O(r)$ on bounded scaled times. For infinite age the bound follows by granting reports of any fixed finite scaled age past the threshold. This proves the converse.

## Making room for a return

For $J_s(\alpha)<1$ use only live reports. Protect every label used in the last $d$ epochs. Such a set is matchable by induction. Extend it to a maximum independent subset of its union with the reported live labels, keeping all protected labels by [matching augmentation](spare-circuits.md). Use a covering matching, then idle the positions of the protected dead labels. Next epoch's protected set is a subset of the set just covered. All live waits are at the cap, and all uses have live reports. Thus every inequality in the drift charge is tight up to the endpoint error and $c=pV_r$ eventually.

Write $R$ for the number of protected dead labels in an epoch. Uses are at least the reported live matching rank minus $R$. A reservation has a last use $j$ epochs ago, $1\le j\le d$, followed by $j$ dead reports. This happens with conditional probability $rq u^{j-1}$ given that use. A live report in between would have forced reuse. Summing and truncating at the horizon,
$$
 \mathbb E_{\rm avg} R\le(q/s)(1-u^d) U_1,\qquad
 U_1\ge\frac{\overline M}{1+(q/s)(1-u^d)} .
$$
Alternatively, choose a fixed maximum matching and activate just its reported-live positions. Every ignored label starts at the cap and stays there, so the proof remains tight and $U_1=sM$. These two constructions give the stated guarantee.

For a circuit of $m+1$ labels with independent exit bits, one can improve the denominator to $1+q(1-u^d)$. With $N$ reported live, pointwise loss is at most $RN/m$ since uses are $\min(N,m-R)$. Conditional on one particular reservation, the first reported failure after its last use forces a redraw. The other $m$ bits on the last draw since then have mean $s$, even conditional on that label's intervening bits. Thus $\mathbb E[RN]=ms\mathbb E R$ as in the [two-source example](spare-held.md).

For $J_s\ge1$ use a fixed maximum matching on every slot regardless of reports. The matched relays have failed exits at total rate $qM$ and first-hop attempts at rate $M$. Per label, end occupancy equals the failure indicator after every slot. Expected admissions are $sH+q$ including the initially vacant first slot. The limiting price is $1+(1+q)/s=2/s$. This also proves the boundary feasibility assertion.

## Distance and mixed ages

If a subgraph has maximum age tending on the scaled clock to the global minimum $\alpha$, delay its earlier reports to that common date. Apply the construction on it with its own matching ranks. The lower bound already grants every label the youngest report, so this suffices for exactness whenever that subgraph meets the floor with slack. For example a single fastest usable label suffices for $\rho<s\beta$. If every report is past the threshold, permanence through $sM$ requires no synchronized reports.

For a path of $D$ control hops at $\ell$ epochs per hop, with $r\ell\to0$ and $r\ell D\to\alpha$, the transition occurs at distance asymptotic to $\alpha_c/(r\ell)$ for the solved low floors. The small-delay law is $P_s(\alpha)=C+(q/s)\alpha+O(\alpha^2)$, obtained by differentiating at zero. Thus a first-order price penalty precedes saturation. Setup penalties and feedback of actual queue losses lie outside this result.

**Growing graphs.** The low-floor law is also uniform along graph sequences. Write $N$ for the number of usable labels and normalize total rates by $M$. Keep $s,b$ fixed, require a common scaled age limit and take a floor $\lambda M$ with fixed $0<\lambda<s^2$. It suffices that
$$
 \frac{N}{M}\left(r+\frac1{Er}\right)\to0 .
$$
Indeed every occupancy, change-count and potential endpoint error above is bounded per label by a common constant times the expression in parentheses. Summing and dividing by the floor makes all these errors vanish. The coefficients of $U_0,U_1$ converge independently of topology and $(U_0+U_1)/M\le1$. For attainment the fixed maximum matching, gated by its reports before the threshold and permanent thereafter, gives the same uniform slack and price as before. No lower bound on the probability of a complete mask is used. In particular, this includes unbounded graph families with bounded $N/M$ and a control distance growing on the scale $1/r$ at fixed hop delay.

## Formal scope

[SparePlateau.lean](../../lean/Sea/SparePlateau.lean) reuses the
[waiting table](../../lean/Sea/SpareAge.lean) with dead stay and
revival weights $U,H$ and separate live stay and failure weights
$J,L$. Thus $H/(U+H)=rs$, $L/(U+H)=rq$ and $J+L=U+H$.

Theorem `increments` checks the biased difference identity before
the cap, with $X,W$ proportional to $sqr u^i$ and
$sqr u^i p^{d-i-2}$. The boundary increments in the identity vanish.
For a table with the stated monotonicity, cap and recurrences,
`strongDiff` and `strongProbe` prove $F_0(i)-V\le uD_0(i)$.
Theorems `step`, `tight` and `telescope` verify the four one-step
bounds, equality for reserved operation and the finite sum with
endpoint terms.

In the price calculation $B,G,Z,X$ with denominator $N$ represent
$\beta,\gamma,z,pV$. Theorems `scale` and `combine` use nonnegativity
of the occupancy charge to take $c=\min(pV,z)$ even if the signed
lower bound is negative. Theorems `determinant` and `premium` compare
the two coefficients and prove the lower premium
$(q/s)(\gamma+c)/\beta$. Theorems `plateau` and `fixed` give the
premium $q/s$ when $z\le pV$ and verify the fixed-matching price
$2/s$ from its limiting counts.

Theorem `reservations` iterates the geometric reservation bound
through $d$ dates. Given the pointwise loss of at most one rank per
reservation and the delivery estimate, `rank` checks the resulting
service guarantee including its error. The queue conditioning,
matching augmentation, table construction and passage to the
limit are mathematical arguments outside this file.

## Independent packet and matching checks

The [rational replay](../../scripts/experiments/spare_plateau.py)
starts at the reported bit and a compatible occupancy. It propagates
every intervening command word through gap cap five, then tries
both commands for holds of two, three and seven slots. This gives
2,268 histories and 13,608 packet checks. The charge tables also
include caps 6, 7, 16 and 64.

Here is the finite identity used to test all the coefficients. In this section $V,z,\beta,\gamma$ denote their finite versions with subscript $r$.
Write $I$ for selection of one label, $K,K'$ for its entering and
final occupancy, $\Delta K=K'-K$, and $\nu_x$ for $\beta$ or
$\gamma$ according to the report. Set $\eta=A/\beta$ and
$C=2+q/s$. With $Y$ admissions and $T$ actual attempts in the
epoch, set $G=(T+\Delta K-(C+\eta)Y)/b$. The occupancy adjustment
prepays the final exit and removes the entering resident's prepaid
exit. In conditional expectation,
$$
 G+\left(\frac1{rs}-1\right)\Delta K
 =I\big[1-(1+\eta)\nu_x\big]+\frac{B}{rs}
 +\frac{(b-1)q/s-1-\eta}{b}I\Delta K,
$$
where $B$ indicates a selected empty relay on a copied failure.
Indeed $Y/b$ has conditional mean $I(\nu_x+\mathbb E[\Delta K]/b)$.
Substitute the occupancy balance and count every rejected first hop.
Adding $c/(rsV)$ times the mean potential change makes the first
two terms on the right nonnegative together. Use multiplier zero
when $V=0$. The last term costs at most a constant times $1+2Ers$
over the horizon since each occupancy decrease requires a successful
redraw and increases outnumber decreases by at most one.

At $s=2/3,r=3/4,d=2$ the geometric bases $u^2$ and $p$ coincide.
The replay gives $pV=1/16>z=1/64$. Ignoring the cap would give
coefficient $23/43$ in place of $1/2$ and reverse the comparison.
These are finite coefficients before endpoint errors. For the
limiting equation $V/z=1$, a 30-term Taylor sum with a geometric
remainder gives the following strict brackets.

| $s$ | Lower endpoint | Upper endpoint |
|---:|---:|---:|
| $1/4$ | 0.917365702 | 0.917365703 |
| $1/2$ | 1.306558641 | 1.306558642 |
| $3/4$ | 2.043791560 | 2.043791561 |

For every graph on one to three sources and three labelled relays,
the script enumerates all matchings. In all 28,152 combinations
of graph, protected set and live mask, a matching of maximum size
on their union covers every protected label. Across 72 ten-epoch
runs it checks the reservation probabilities at every date and
the resulting mean service guarantee using exact report histories
grouped by gaps and mask.

## Connected nodes

- Uses [A short reservation gives the exact price crossing for one spare relay](spare-held.md)
- Uses [A graph scaling law for stale reports](aged-graph.md)
- Uses [The full cost and delivery boundary for a held matching on any bipartite graph](matching-held.md)
- Uses [One spare on a graph](spare-circuits.md)
- Enables [Why the best use of a spare relay changes at ten slots](../../causeways/spare.md)
- Enables [When one queue policy beats every eligible held policy on both measures](spare-joint.md)
- Enables [A joint advantage before one mean redraw interval on any matching graph](multi-cross.md)
- [Research index](../../INDEX.md)

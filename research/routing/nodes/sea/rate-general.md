---
id: "sea-rate-general"
title: "A limiting delivery and transmission region on finite networks"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-rare-general", "sea-rare-residual", "sea-epoch", "anchor-rate"]
enables: ["causeway-rate"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/RateGeneral.lean", "theorems": ["Routing.RateGeneral.dist_nonneg", "Routing.RateGeneral.dist_covers", "Routing.RateGeneral.dist_bound", "Routing.RateGeneral.finite_geometric", "Routing.RateGeneral.repair"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/rate_general.py", "command": "python scripts/experiments/rate_general.py", "last_exit_code": 0}]}
extension_hooks: ["H55"]
---

# A limiting delivery and transmission region on finite networks

**A finite information state suffices to compute a whole limiting
tradeoff.** Divide expected deliveries and transmission attempts by the
same number of offers. Call the resulting point $(y,t)$ and allow a
private initial coin. Under the hypotheses below the attainable regions
at redraw probability $r=c/N$ converge in Hausdorff distance at rate
$O(N^{-1/3})$. On a frozen network the rate improves to $O(N^{-1})$.

At every positive floor strictly below the largest limiting $y$, the
least pooled cost $t/y$ converges with the same error order. At the
largest limiting $y$ itself, even feasibility for **every** finite
horizon does not guarantee convergence.

## Exactly which networks?

Use $N$ decision epochs and a fixed number of offers per epoch. Count
each epoch's payments in units of that number of offers. Assume the
following conditions.

* There are finite signal and action sets and a fixed finite set of
  information states. Each state has a fixed action menu independent of the horizon
  and redraw probability. The controller can compute its initial and
  current state from its
  signals and remembered actions. At **every** history, including
  histories after deviations, its nonempty menu, the conditional mean
  payment pair $g_r(s,a)$ and the conditional next-state row $P_r(s,a)$
  depend only on the state and selected action. These laws apply for
  arbitrary run lengths. An action can itself be a complete causal
  program for the signals within one epoch.
* The initial state law $\nu_r$, payments and rows are rational
  functions near $r=0$ with their continuous right limits. At the
  frozen law, rows on unreachable histories can use the right limits.
  More generally, the Taylor bounds below suffice.
* A policy's point equals its expected sum of payments divided by $N$,
  up to a terminal correction of norm at most $b_0/N$. Both payment
  pairs and final normalized points lie in $[0,M]^2$. Use the maximum
  norm on points. Random seeds are independent of the environment.

The physical network can have hidden queues and correlated links. For
example, [fixed positive report ages](../proofs/rare-general.md) allow
a table of queues indexed by hidden completions. A held command
optimizes **after** averaging over those completions. Prepaying final
service in the [packet ledger](epoch.md) gives $b_0=0$. A fixed
finite-memory queue rule can also be evaluated using hidden states
with a single prescribed action. For the unrestricted queue sender,
finite trees at each horizon alone do not supply a fixed finite
information state. This theorem makes no such reduction.

Write $K_N(c)$ for the attainable region. Independent initial
randomization gives the convex hull of finitely many history programs.
For a direction $u$ with $\|u\|_1\le1$, a support value maximizes
$u\cdot(y,t)$. Ignoring the bounded terminal correction, backward
induction for this scalar reward uses one maximizing action per
information state and remaining horizon. No past history can improve
on those conditional maxima. This proves the reduction even when the
original class permits arbitrary history dependence.

## Only first-order changes of transition probabilities survive

Take row norms to be sums of absolute values and matrix norms their
maximum over rows. Uniformly over actions suppose
$$
 \|P_r-P_0-rP'_0\|\le a r^2,\quad
 \|g_r-g_0\|_\infty\le b r,\quad \|\nu_r-\nu_0\|_1\le d r.
$$
Replace the data by $\nu_0,g_0,P_0+cP'_0/N$. The linearized rows
are stochastic for sufficiently large $N$ since at any zero entry
the derivative is nonnegative and the row derivatives sum to zero.
The support error is at most $A(c)/N$, where
$$
 A(c)=b_0+bc+Mdc+Ma c^2/2.
$$
Indeed a continuation with $n$ epochs has norm at most $Mn/N$.
At one backup the transition error therefore costs at most
$a(c/N)^2 Mn/N$. Sum from $n=0$ to $N-1$ and add the payment,
initial and terminal errors. The [nonexpansive backup](rare-residual.md)
allows the optimizing actions to change. The same estimate works for
any fixed schedule of state-based rules. For compact convex regions,
the supremum of the support errors over this dual unit ball equals the
Hausdorff distance, by separating a point from the other region enlarged
by a maximum-norm ball.

## Independent random phase lengths

Fix a positive integer $k$. In the linearized problem run $k$ phases.
Before each prospective decision, end the phase with probability
$k/(k+N)$, otherwise act once and repeat the test. All these coins are
independent. The controller learns the phase, with no preview of
future lengths. The total number $S$ of actions has mean $N$ and
variance $N+N^2/k$. Keep the denominator $N$.

Any fixed-length rule can be stopped at $S$ or extended by arbitrary
legal actions. Conversely the sender can simulate the phase coins on a
fixed run, padding if they end early and stopping at $N$ otherwise.
With the same trajectory until truncation, the two expected points
differ by at most
$$
 M\,\mathbb E|S-N|/N\le M\sqrt{1/N+1/k}.
$$
This works in both directions. In particular the clock never grants
information about the environment.

For a given direction, abbreviate $u\cdot g_0$ to $g$. A selection
$\sigma$ chooses one action in each state. Subscripts on matrices and
vectors indicating this choice are suppressed for the next calculations.
Put
$$
 A=I-P_0,\quad B=cP'_0,\quad C=kI-B,\quad
 R_N=(NA+C)^{-1}.
$$
For continuation $f$, a phase run under $\sigma$ gives
$R_N(kf+g)$. The matrix $R_N$ is nonnegative with row sums $1/k$ by
the geometric series. The optimal phase operator $J_N$ takes the
componentwise maximum over selections. A **single** selection attains
all components. In fact its value $w$ solves
$$
 (k+N)w=kf+\max_\sigma\{g_\sigma+N(P_{0,\sigma}+B_\sigma/N)w\}.
$$
Division by $k+N$ gives a contraction. Choosing attaining rows at the
fixed point proves the assertion and conditioning on each coin proves
optimality over histories. The region's support is $\nu_0 J_N^k 0$.

## A computable limiting polytope for each grid size

For each selection let $\Pi$ be the projection onto $\ker A$ along
$\operatorname{ran} A$. These spaces are complementary. If $v=Az$ and
$P_0v=v$, then $nv=(I-P_0^n)z$ stays bounded, forcing $v=0$.
Let $G$ invert $A$ on its range and vanish on its kernel. Then
$AG=GA=I-\Pi$.

Each entry of $R_N$ is bounded and rational in $1/N$, so
$R=\lim_{N\to\infty}R_N$ exists. Multiplication of the inverse equations
by $1/N$, or by $\Pi$ on the appropriate side, gives
$$
 AR=RA=0,\qquad \Pi C R=R C\Pi=\Pi .
$$
These equations determine $R$ since $\Pi C$ on $\ker A$ has inverse
$R$ there. This permits exact elimination for rational inputs. No
assumption of a single closed class or of aperiodicity is used.

Define $Jf=\max_\sigma R_\sigma(kf+g_\sigma)$. The maximum again
has a simultaneous attaining selection by finiteness and passage to
a subsequence. The polytope $L_k(c)$ with support $\nu_0 J^k 0$
is the convex hull of the following finite list. Choose one selection
per phase. Start both continuation columns at zero and replace them
successively by $R_\sigma(kf+g_{0,\sigma})$ in reverse phase order.
Average the final pair of columns with $\nu_0$. Thus rational data and
rational $c$ give a rational polytope. To evaluate just one direction
one can use $k$ maximizations in place of enumerating all lists.

### An error bound independent of the winning actions

Let $D=\max_\sigma\|G_\sigma\|$ and
$\beta=\max_\sigma\|B_\sigma\|$. For **either** ordering
$(X,Y)=(R_N,R)$ or $(R,R_N)$ we have
$$
 N(R_N-R)=(I-XC)G(I-CY).
$$
For the first ordering use $I-R_N C=NR_N A$ and
$\Pi(I-CR)=0$. For the second use $I-C R_N=NA R_N$
and $(I-RC)\Pi=0$.

Both $J_N$ and $J$ are nonexpansive, with first increment of norm
at most $M/k$. At stage $j\le k$, take $f$ to be the preceding iterate
of the operator being optimized and choose its simultaneous maximizing
selection. Its value $w=Y(kf+g)$ then satisfies
$\|w\|\le M$ and $\|w-f\|\le M/k$. Consequently
$$
 \|(I-CY)(kf+g)\|=\|g+k(f-w)+Bw\|\le M(2+\beta).
$$
Since $\|I-XC\|\le 2+\beta/k$, that selection loses at most
$MD(2+\beta)^2/N$ when evaluated by the other resolvent at the same
$f$. For the upper comparison use the finite winner at its preceding
iterate and bound the other operator from below by that selection.
For the reverse comparison use the limiting winner at its own preceding
iterate. Nonexpansiveness adds just the previous distance. Induction
therefore costs at most $kMD(2+\beta)^2/N$ in total.

Combining the three approximations gives
$$
 d_H(K_N(c),L_k(c))\le
 \frac{A(c)+kMD(2+\beta)^2}{N}+M\sqrt{1/N+1/k}.
$$
For fixed $k,l$, compare both polytopes to $K_N(c)$ and send $N$ to
infinity. Their distance is at most $M(1/\sqrt{k}+1/\sqrt l)$.
Completeness of the compact subsets of the bounded box gives a compact
convex limit $K(c)$ with
$$
 d_H(L_k(c),K(c))\le M/\sqrt k.
$$
Take $k=\lceil N^{2/3}\rceil$ in the two bounds to get the claimed
$O(N^{-1/3})$ rate, uniformly for $c$ in a compact interval. Comparing
the two linearized finite recursions at $c,c'$ also gives
$d_H(K(c),K(c'))\le M\max_\sigma\|P'_{0,\sigma}\||c-c'|/2$
by the same sum over remaining horizons.

For implementation one may first fix a large $k$, choose phase lists
and a coin on their limiting polytope, and then take a sufficiently long
run. For a fixed list its finite clock value converges by composition
of its $k$ matrices. Simulating the clock at the fixed horizon costs at
most the truncation bound above, and returning to the true rows adds
at most $A(c)/N$. The sharper bound for maximizing actions need not
hold for every individual list.

## Frozen networks

At $c=0$ the limit is already $L_1(0)$, the convex hull of
$\nu_0\Pi_\sigma g_{0,\sigma}$. To see this, fix a direction and solve
$$
 (1+\lambda)v_\lambda=\max_\sigma
       (\lambda g_\sigma+P_{0,\sigma}v_\lambda).
$$
A common winning selection persists for all sufficiently small
$\lambda>0$. Its solution and the tests for winning are rational
functions of $\lambda$, with finitely many selections. Boundedness
then gives $v_\lambda=v+\lambda z+O(\lambda^2)$, where
$v=\max_\sigma \Pi_\sigma g_\sigma$ by the resolvent limit.
Comparing coefficients gives $v=\max_\sigma P_{0,\sigma}v$ and,
state by state, $v+z=\max_\sigma(g_\sigma+P_{0,\sigma}z)$ among rows
tied in the first comparison. Thus the unscaled ordinary backup
$Tf=\max_\sigma(g_\sigma+P_{0,\sigma}f)$ satisfies
$T(nv+z)=(n+1)v+z$ for all sufficiently large integers $n$.
Nonexpansiveness yields $\|T^N0-Nv\|=O(1)$ in this direction.

To obtain a uniform outer bound, cut the dual unit ball into finitely
many polytopes according to the maximizing vertex of $L_1(0)$.
The preceding bound at the finitely many corners extends throughout
each cell by convexity of finite support values and linearity of the
limiting support on that cell. For an inner bound, run each selection
unchanged. Its sum of transition matrices differs from $N\Pi$ by
$(I-P_0^N)G$, uniformly bounded. Taking the convex hull and allowing
the terminal correction proves the $O(N^{-1})$ claim.

## Positive floors and the top edge

Write $d_*=\max_{K(c)} y$. A floor $\rho>d_*$ eventually fails.
For $0<\rho<d_*$ put
$$
 F(K,\rho)=\min\{t/y:(y,t)\in K,\ y\ge\rho\}.
$$
If two regions in the box have distance at most $\epsilon$ and both
reach $\rho+h$ for some $h>0$, then
$$
 |F(K,\rho)-F(K',\rho)|\le
 \epsilon\left(\frac{1+M/\rho}{\rho}+\frac{M}{h\rho}\right).
$$
Indeed approximate a minimizing $(y,t)$ by $(u,v)$ in the other
region. Take $(w,s)$ there with $w\ge\rho+h$. Mix with weights $h$
on $(u,v)$ and $\epsilon$ on $(w,s)$, normalized by $h+\epsilon$.
Then $hu+\epsilon w\ge(h+\epsilon)\rho$ and
$$
 y(hv+\epsilon s)-t(hu+\epsilon w)
 \le\epsilon\{h(y+t)+My\}.
$$
Divide by $y(hu+\epsilon w)$ and reverse the roles for the other
bound. In particular one may take $h=(d_*-\rho)/2$ for all large
$N$. The norm and floor estimates give convergent enclosures from
$L_k(c)$ whenever the floor is strictly interior.

At $d_*>0$, allowing a slack equal to any vanishing Hausdorff error
bound restores convergence to the least cost on the top face. A
nearest finite point to its minimizer is then feasible, and every
subsequential limit of finite optimizers belongs to the face.
Without slack, consider an initial irreversible choice of two
periodic routes. A delivers on even dates at two attempts per delivery.
B delivers on odd dates at four attempts per delivery. Dates start
at one and other dates cost nothing. Both limiting rates are $1/2$.
At floor $1/2$, an even horizon permits A alone and costs $2$.
An odd horizon requires B with probability at least $1/2$. Its
optimal equal mixture costs $3+1/N$. This finite frozen example has
no limiting constrained cost at the exact top floor.

## Checks

[RateGeneral.lean](../../lean/Sea/RateGeneral.lean) proves an independent
version of the clock estimate. Reverse a direction to use minima.
On a common integer grid let $d$ bound the one-step backup of zero
in absolute value. From the signed row minima and both finite tables'
Bellman equations, `finite_geometric` derives the two axis bounds
and the rectangle recurrence used in
[RareClock](../../lean/Sea/RareClock.lean). It proves
$k^2\|U_N-V_k\|_\infty^2\le d^2 kN(k+N)$ in grid units.
In normalized payment units $d=M/N$ suffices. The theorem `repair`
checks both mixture inequalities and positivity after clearing
denominators. The stochastic coupling, projection limits and
convex-geometric arguments above are written proofs.

[rate_general.py](../../scripts/experiments/rate_general.py) checks
the two matrix identities and Bellman estimates by exact arithmetic
on a four-state network. A transient source chooses an alternating
cheap route or a premium route. In the frozen law both closed classes
persist. Innovations can transfer traffic between them. The replay
tests eight stationary selections, three redraw scales, two horizons,
three phase counts and ten signed directions. It also checks the
periodic top-floor example separately.

## Connected nodes

- Uses [A limiting crossover for every fixed vector of positive report ages](../proofs/rare-general.md)
- Uses [From Bellman residuals to a uniform horizon error](rare-residual.md)
- Uses [What one held relay command costs](epoch.md)
- Uses [When can a private coin save attempts?](../../anchors/rate.md)
- Enables [The price of a delivery guarantee](../../causeways/rate.md)
- [Research index](../../INDEX.md)

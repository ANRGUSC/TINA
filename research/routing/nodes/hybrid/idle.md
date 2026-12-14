---
id: "hybrid-idle"
title: "A free idle in place creates two more optimal search policies"
state: "S6"
track: "hybrid"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-queue-rate", "proof-held-rate", "sea-price-probe"]
enables: ["causeway-rate"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Hybrid/Idle.lean", "theorems": ["Routing.Idle.idle_mean", "Routing.Idle.lines", "Routing.Idle.vertices", "Routing.Idle.ordered"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/idle.py", "command": "python scripts/experiments/idle.py", "last_exit_code": 0}]}
extension_hooks: ["H60"]
---

# A free idle in place creates two more optimal search policies

Suppose the [queue sender](../proofs/queue-rate.md) can decline an
offer while keeping the installed route. An idle costs no transmission
and admits nothing. All residents still try to leave. The delivery
floor still counts all $H=3E$ offers. Let $r$ be the probability of
an independent redraw between epochs and take
$r\to0$ with $c=Er\to\infty$. The sender observes pre-offer queues
and remembers its actions. Redraws are hidden.

Write $y=\mathbb E Y/H$ for the fraction delivered including recovery
and $f=\mathbb E(F+J)/H$ for failed exits and rejections per offer.
**The lower boundary is the polygon through these five points.**
The price column gives the slope from the preceding row.

| Policy | $y$ | $f$ | Price |
|---|---:|---:|---:|
| Idle throughout | $0$ | $0$ | |
| Use A alone | $1/2$ | $1/2$ | $1$ |
| Search, idle first with one or two residents | $19423/24576$ | $6513/8192$ | $7251/7135$ |
| Search, idle first with two residents | $1403/1536$ | $493/512$ | $15/11$ |
| Search without these idles | $31/32$ | $4233/3872$ | $285/121$ |

Let $L$ interpolate the table linearly. At every fixed required
fraction $0<\rho<31/32$, the least pooled attempts per delivery are
$$
 2+L(\rho)/\rho+O_\rho(r+1/c).
$$
At a floor of $3/4$ choose the first search policy with probability
$6144/7135$ and use A alone otherwise. The limiting pooled cost
falls from $16817/5445$ without the idle to $64331/21405$ with it.
This reverses the ranking against the [held limit](../proofs/held-rate.md)
$38999/12896$. Keeping the original held action set gives a unique
crossing on the third edge at
$$
 \rho_* = \frac{199/704}{2+15/11-38999/12896}
          = \frac{80197}{96326}\approx 0.832558.
$$
The queue sender with the extra action is cheaper below this fraction.
The corresponding crossing [without the idle](../proofs/queue-rate.md)
is about $0.549940$.

## Four lower bounds for every history policy

With recovery each admission counts as one delivery. The packet ledger
gives two successful hops per admission plus failed exits and rejected
hops. Idling adds no hop. At a price $\lambda$ bound the score $f-\lambda y$ from below by a
constant $h$, up to a vanishing error. Use the
[conditional test calculation](../sea/price-probe.md). For analysis
keep track of the tests since the last independent draw, including a
draw that repeats a mask. With $k$ failed residents and a tested
working lane, assign $v_k$. With no tested success assign $U_k$.
Set $v_0=0$ and write $X,Z,W$ for successive differences in $v$.
The conditional averages are
$$
 U_0=B=(16X+6Z+W)/32,\quad U_1=2B,\quad
 U_2=X+Z+W/6,\quad U_3=v_3.
$$
On the first slot of a fresh mask the expected value after testing
zero or one lane is $M_0=B$. Testing two gives $M_1=B+D_1$ and
testing three gives $M_2=B+D_1+D_2$, where
$32D_1=10X$ and $32D_2=5X+10Z$. Put $M_{-1}=B$.

One epoch has three slots. With a tested success, an admission on
the first slot exposes $k+1$ lanes to a fresh mask. A miss exposes
only $k$ and costs at least $\lambda/3$ in the average epoch score.
When no success has been seen, postponing all new tests admits
nothing. This gives the following sufficient inequalities.
$$
\begin{aligned}
 h+v_k&\le k-\lambda+M_k &&(k=0,1,2),\\
 h+v_k&\le k-2\lambda/3+M_{k-1} &&(k=0,1,2),\\
 h+U_k&\le k+M_{k-1} &&(k=0,1,2,3).
\end{aligned}
$$

Here are the certificates. All three gaps are positive.

| $\lambda$ | $h$ | $X$ | $Z$ | $W$ |
|---:|---:|---:|---:|---:|
| $1$ | $0$ | $4/3$ | $17/12$ | $13/6$ |
| $7251/7135$ | $-58/7135$ | $9552/7135$ | $2024/1427$ | $16624/7135$ |
| $15/11$ | $-199/704$ | $16/11$ | $16/11$ | $57/22$ |
| $285/121$ | $-2301/1936$ | $16/11$ | $216/121$ | $406/121$ |

To obtain them put $a_i=\min(D_i,\lambda/3)$. Equating the better
live action in each state and taking equality when all lanes are
blocked gives
$$
 h=B-\lambda,\qquad X=1+a_1,\qquad
 Z=1+D_1+a_2-a_1,\qquad W=1+\lambda+D_2-a_2 .
$$
The switch points $D_i=\lambda/3$ give the last two prices. When
both idles are preferred, equating $h$ with the A-only score
$(1-\lambda)/2$ gives the second price. At price one the all-blocked
inequality can be slack. Reduce $W$ to give $B=1$ and $h=0$.
Direct substitution checks every inequality, including the option
to postpone probing after one or two failures.

### Why these comparisons suffice

Condition on the seed, observed history and past flags. If $A$ is
the assigned value at the start of an epoch and $m$ the fresh mean
for the actual first action, the expected change over that epoch is
at least $r(m-A)$. Indeed the first slot of a redraw contributes the
fresh comparison. On copies, and thereafter within the epoch, a new
test after failures alone preserves the conditional mean. A test with
a known success has nonnegative increment since the gaps are positive.
The initial fresh slot has $m=A=B$.

Add this inequality in expectation to $r$ times the mean score of
the three offers in that epoch, counting deliveries by admission. Outside redraw epochs and epochs
containing a new test, the count stays fixed. The displayed comparisons
then give at least $rh$ for the score term plus $r(m-A)$, path by
path. On the exceptional epochs the same expression has shortfall
$O(r)$. There are at most three new tests per constant segment and
at most $1+c$ segments in expectation. The actual value changes
telescope to a bounded difference. Division by $Er$ gives
$$
 f-\lambda y\ge h-O(r+1/c).
$$
This permits arbitrary switches, rejections, postponed tests and
private randomization. Even on a dead segment only three packets
can enter. Thus $y\le31/32+O(r+1/E)$.

## How the policies attain the bounds

For A alone stay when A is empty and idle when full. Each constant
segment settles after at most one transient slot, giving the second
point since A works with probability $1/2$.

For search keep an empty target, initially A. If all relays are
full, idle. Otherwise install the target if necessary. When already
installed, idle on the first slot of an epoch exactly at the
resident counts in the chosen row of the table. Stay otherwise.
After service choose any lane that just succeeded if there is one.
The sender knows the tested set and can read these successes from the
next queue vector. If none succeeded, retain the target if empty or
pick any empty lane if available.

Once a success occurs on a constant mask, the chosen target works.
It takes at most one change to install it and it remains the target.
Until success each new failed test adds a resident, and each test
requires at most a change, a first-slot idle and a stay. Thus only
a bounded number of slots per segment precede settlement. On the
remaining epochs the live comparison for the prescribed action or
the all-blocked comparison is tight at both prices adjacent to the
point. Full search uses just the last price.

In fact the expected value change used above is now exactly
$r(m-A)$. After any success the policy tests no other empty lane
before the next draw. The only other tests beyond the fresh first
slot either repeat known outcomes or preserve the conditional mean.
Consequently the same summation gives equality up to $O(r+1/c)$.
At each interior search point the two distinct tight prices determine
both coordinates to this accuracy. For full search the delivery
fraction follows from service on every settled nonempty mask and
the one tight price gives $f$. This argument allows interruptions
during search.

Each certified line passes through both stated endpoints. The prices
are strictly increasing, so the maximum of the four lines is $L$.
An initial coin fills each edge. A delivery error of $O(r+1/c)$ can
be corrected at a fixed interior target by mixing in full search or
permanent idling with probability $O_\rho(r+1/c)$. Since each intercept
is nonpositive, a line tight at $\rho$ also bounds the ratio from
below at every $y\ge\rho$. The final vertex describes an attainable
limit, without asserting finite feasibility at that exact floor.

## Checks

[Idle.lean](../../lean/Hybrid/Idle.lean) checks the resident-only
fresh mean, the scaled integer inequalities, equality of the
adjacent lines at the vertices and their order in `idle_mean`,
`lines`, `vertices` and `ordered`. For zero residents the idle
inequality follows from the admission inequality and positive price.
[The exact replay](../../scripts/experiments/idle.py) checks the
inequalities independently, simulates all 312 incoming queue,
installation, target and mask combinations for each search policy,
then solves the four-state stationary equations for the settled counts.
It recovers the same points and checks the crossing. The asymptotic
summation and policy argument are in prose.

## Connected nodes

- Uses [The optimal queue sender has three operating regimes](../proofs/queue-rate.md)
- Uses [The least pooled cost of a held route at a delivery floor](../proofs/held-rate.md)
- Uses [What the next queue test does to a price bound](../sea/price-probe.md)
- Enables [The price of a delivery guarantee](../../causeways/rate.md)
- [Research index](../../INDEX.md)

---
id: "proof-spare-joint"
title: "When one queue policy beats every eligible held policy on both measures"
state: "S7"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-joint-graph", "proof-spare-frontier", "proof-spare-biased", "proof-spare-held", "proof-spare-plateau", "proof-aged-graph"]
enables: ["causeway-spare", "oracle-spare-audit", "proof-multi-cross"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Causeway/SpareJoint.lean", "theorems": ["Routing.SpareJoint.signed", "Routing.SpareJoint.sign", "Routing.SpareJoint.expansion", "Routing.SpareJoint.increasing", "Routing.SpareJoint.late", "Routing.SpareJoint.chord", "Routing.SpareJoint.choice", "Routing.SpareJoint.saving", "Routing.SpareJoint.necessary", "Routing.SpareJoint.threshold"], "sorry_count": 0, "axioms_checked": true}], "python": [{"path": "scripts/experiments/spare_joint.py", "command": "python scripts/experiments/spare_joint.py", "last_exit_code": 0}]}
extension_hooks: ["H69", "H70"]
---

# When one queue policy beats every eligible held policy on both measures

There are two different questions. At a given delivery floor, which controller can buy the cheapest delivery? And can a **single** queue policy beat both the throughput of the fastest held policy and the efficiency of the cheapest eligible one?

For two sources, any pair of three relays matchable, three-slot epochs, fair independent exits and a floor of $5/4$, the two answers change at **different report ages**. Let $\alpha=ar$ in the limit. The [held and queue cost comparison](spare-held.md) changes at $0.05756893624\ldots$. Simultaneous strict dominance starts at
$$
 \boxed{0.074491875081129205<\alpha_J<0.074491875081129206.}
$$
At exactly this second threshold no strict joint advantage is possible in the limit. The result is about uniform positive margins in expected metrics. It allows the two extremal held policies to be different.

## A graph theorem

Use the [one-spare graphs](spare-biased.md) with independent common-$s$ exit bits, $0<s<1$. Both controllers face the same offers, retry law and final recovery. A queue policy sees all occupancies and can coordinate free matching changes each slot. A held policy sees only its commands and complete reports through $a\ge1$ epochs ago, can choose any partial matching each epoch and must use it for all $b\ge2$ slots. No setup costs. Neither sees a current redraw. Fix the graph and $b$, let $r\to0$, $Er\to\infty$ and $ar\to\alpha$.

Let $Q(y)$ denote the least queue price in attempts per delivery at total rate $y$, $M$ the matching size and $d$ the unique circuit size. Put
$$
 Y=sM+s-s^d,\qquad H(\alpha)=sM+e^{-\alpha}(s-s^d).
$$
These are respectively the queue and [held capacities](aged-graph.md). Write $P_s(\alpha)$ for the [held price bound](spare-plateau.md). There is a unique $\alpha_J>0$ solving
$$
                    Q(H(\alpha_J))=P_s(\alpha_J).
$$

**For every fixed floor $0<\rho<s^2 M$, there exists a single queue policy sequence with both strict limiting advantages over all eligible held controllers if and only if $\alpha>\alpha_J$.** This is the same threshold for every floor in that interval. For any higher floor below held capacity the forward construction still works above the threshold. The converse works wherever the lower price bound is attained by an eligible held policy.

Indeed $Q$ is continuous and strictly increasing above $sM$, by the straight or piecewise linear frontier of total attempts with a positive premium. $H$ decreases strictly, and $P_s$ rises continuously until it plateaus. At zero age $P_s$ is the basic price while $Q(Y)$ exceeds it. At infinite age $Q(sM)$ is the basic price while $P_s$ exceeds it. This gives existence and uniqueness. At a positive gap $P_s-Q(H)$ choose $y$ just above $H$ but below $Y$, with $Q(y)<P_s$. The computed mixture at $y$ beats every held policy simultaneously. Conversely the maximum expected delivery rate is attainable up to vanishing error and exceeds the floor. Beating it requires $y>H$. If a held controller attains $P_s$ while eligible, then $Q(y)>Q(H)\ge P_s$ rules out a joint win on the other side, including equality. Take subsequences if needed. The low-floor condition ensures exactly these two witnesses. Strict margins persist for sufficiently advanced finite members of every scaling sequence by the uniform bounds and interior slack.

## Exact extension to a high floor

The cost of meeting $5/4$ is the original high-rate question. Here $Q(y)=3+(2/7)(1-1/y)$ for $1\le y\le11/8$ by the [short-epoch proof](spare-frontier.md). Set $z=e^{-\alpha}$. Then
$$
 H=1+3z/8,\qquad Q(H)=3+\frac{6z}{7(8+3z)},\qquad
 P_{1/2}=3+\frac{3(1-z)+\alpha z}{2(1+z)}
$$
on $0\le\alpha<\log(3/2)$, precisely the common strict-feasibility interval. The reservation policy attains the price bound while delivering strictly more than $5/4$ through $\alpha=1/8$. This includes the entire region needed for necessity. The joint root solves
$$
 7(8+3z)\big(3(1-z)+\alpha z\big)=12z(1+z).
$$
For sufficiency let $\epsilon=P_{1/2}-Q(H)>0$ and take
$$
 y=H+\min\{(11/8-H)/2,\epsilon\}.
$$
Then $Q(y)-Q(H)\le(2/7)\epsilon$ since $H\ge1$. This choice leaves strict room on both axes. The same argument covers all positive floors through $5/4$ as long as both systems have strict capacity slack.

## A concrete operating point

At $\alpha=0.06$, the queue policy meeting $5/4$ is cheaper but **no** queue policy can achieve both strict improvements. At $\alpha=0.10$, use full search with probability $14/15$ and a fixed pair otherwise. Flip that coin once before traffic. The [rational check](../../scripts/experiments/spare_joint.py) bounds the exponent by a Taylor remainder, brackets the root, checks the policy at 405 ages in the common interior and gives these limiting comparisons.

| Metric | One queue policy | Best eligible held value |
|---|---:|---:|
| Deliveries per slot, higher is better | $27/20=1.35$ | $1+3e^{-0.1}/8<1.34$ |
| Attempts per delivery, lower is better | $83/27$ | $P_{1/2}(0.1)>83/27+3/125$ |

The difference in deliveries exceeds $1/100$ per slot. The saving exceeds $3/125$ attempts per delivered packet. Loss of a source offer, rejection at a full relay and a failed exit are distinct. The first metric compares total delivered traffic. It does not isolate overflow at a particular buffer or establish a sample-path ordering.

## Arithmetic of the strict comparison

[SpareJoint.lean](../../lean/Causeway/SpareJoint.lean) uses a common
integer scale $n$ for $1,z,\alpha z,H,P_{1/2}-3,Q(H)-3$, represented by
$n,Z,A,h,R,q$. Theorems `signed` and `sign` check

$$
 n\bigl[7(8n+3Z)(3(n-Z)+A)-12Z(n+Z)\bigr]
 =14(n+Z)(8n+3Z)(R-q).
$$

After division of the bracket by $Z^2$, put $d=e^\alpha-1$.
The result is
$168d^2+219d+56\alpha d+77\alpha-24$.
Theorems `expansion`, `increasing` and `late` verify the expansion,
strict increase for increasing $d$ and nondecreasing nonnegative age,
and positivity for $8d\ge1$. Since $d\ge\alpha$, the only ages where
necessity needs a sharp held price lie below $1/8$.

Theorem `threshold` checks the equivalence between a positive
bracket and strict improvement over both benchmarks on the queue
chord. It uses delivery and attempt denominators $16n$ and $112n$.
The delivery numerator is
$16h+\min(11n-8h,16(R-q))$. Theorems `choice` and `saving`
show that at least half the spare capacity remains and the price
advantage is at least $5(R-q)/(7n)$. Theorem `necessary` allows any
attempt rate on or above the chord. The controller bounds, the
separate witnesses for held rate and held price, and the exponential
relation between age and survival are inputs to this arithmetic.

## Connected nodes

- Uses [One spare relay gives simultaneous improvements at large report ages](joint-graph.md)
- Uses [Exact delivery and transmission cost on a circuit with one spare relay](spare-frontier.md)
- Uses [Exact price on every bipartite graph with one spare relay](spare-biased.md)
- Uses [A short reservation gives the exact price crossing for one spare relay](spare-held.md)
- Uses [At a finite report age, stale information stops saving transmissions](spare-plateau.md)
- Uses [A graph scaling law for stale reports](aged-graph.md)
- Enables [Why the best use of a spare relay changes at ten slots](../../causeways/spare.md)
- Enables [Independent replay of the waiting rules and price thresholds](../oracles/spare-audit.md)
- Enables [A joint advantage before one mean redraw interval on any matching graph](multi-cross.md)
- [Research index](../../INDEX.md)

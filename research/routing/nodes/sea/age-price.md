---
id: "sea-age-price"
title: "What the failure counts imply about price"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-return-flag", "proof-return-gap"]
enables: ["proof-age-mask"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/AgePrice.lean", "theorems": ["Routing.AgePrice.matroidPrice", "Routing.AgePrice.Tests.charge", "Routing.AgePrice.Tests.price", "Routing.AgePrice.independentObstruction", "Routing.AgePrice.fairCounterexample", "Routing.AgePrice.searchIdentity", "Routing.AgePrice.searchLower", "Routing.AgePrice.rankOneCharge", "Routing.AgePrice.rankOnePrice", "Routing.AgePrice.rankOneObstruction", "Routing.AgePrice.correlatedPrice", "Routing.AgePrice.Three.maskTable", "Routing.AgePrice.Three.lower", "Routing.AgePrice.Three.balance_iff", "Routing.AgePrice.Three.endpoint"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H85"]
---

# What the failure counts imply about price

[AgePrice.lean](../../lean/Sea/AgePrice.lean) checks the finite calculations behind the [queue premium](../proofs/age-mask.md) and the [two counterexamples](../friction/age-mask.md). The namespace is `Routing.AgePrice`. The file uses natural numbers and cross multiplication. Expected counts share a denominator, while the two probability bounds may have different denominators.

## From tests to the upper bound

Write $s$ for the marginal success floor, $q=1-s$ and $t$ for the conditional success floor. A finite tree records tests after the opening. Leaves have integer masses. A test splits live from dead outcomes, while a mixture combines histories without charging a test. At a test of mass $M$ with live mass $L$, the hypothesis $tM\le L$ gives $t(M-L)\le(1-t)L$. Summing through the tree, `Tests.charge` proves $tz\le(1-t)k$ for total failures $z$ and successes $k$.

If the opening retains expected rank at least $sY$ and each new success uses one remaining rank unit, then $k\le qY$. From $f\le q(f+Y)+z$, `matroidPrice` and `Tests.price` give

$$
stf\le tqY+tz\le tqY+(1-t)qY=qY.
$$

## Why the proposed constant grows

For service $Y=sm$ and premium $f/Y\ge q/s$, `independentObstruction` forces the proposed constant $C$ in $C/(sY)$ to satisfy $C\ge sqm$. For $C=c/a$ with positive integer $a$, `fairCounterexample` takes $s=1/2$ and $m=4c+1$.

For the correlated rank-one family, `searchIdentity` and `searchLower` give

$$
2\sum_{j=0}^{d-1}\min(j,K)=K(2d-K-1)\ge K(d-1).
$$

Here $K$ labels are tested on the all-dead path. Given the resulting bounds on live admissions and failures, `rankOnePrice` averages over paths and transfers the bound to any positive floor $\rho\le y$. The premium is at least $(d-1)(\rho-Y+1/4)_+/(2\rho)$. At capacity `rankOneObstruction` forces $C\ge(d-1)/16$.

## Three relays at capacity

`Three.maskTable` enumerates all eight masks. The pair transition rows are $(20,10,2)/32$ from zero residents and $(10,20,2)/32$ from either positive count. The singleton contributes $12/32$ failures and total service is $50/32$. The two tail inequalities imply empty probability $p\le5/11$ and full probability at least $1/16$. Thus $f\ge1-p+1/16+3/8\ge173/176$. The balance equations give $(80,85,11)/176$. `Three.endpoint` proves the lower bound and exhibits equality at **$173/275$ failures per delivery**.

The queue coupling, matroid extension and passage to limiting count laws remain in the linked arguments. Lean 4.19.0 checks the module with `Std` alone. The public proofs use at most `propext`, `Classical.choice` and `Quot.sound`.

## Connected nodes

- Uses [How much can perfect change notifications save on an arbitrary graph?](../proofs/return-flag.md)
- Uses [A strict gap after a silent redraw on three correlated relays](../proofs/return-gap.md)
- Enables [What a live mask saves over queues](../proofs/age-mask.md)
- [Research index](../../INDEX.md)

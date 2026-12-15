---
id: "friction-age-mask"
title: "A live mask saves at most a constant divided by the delivery floor"
state: "S3"
track: "oracle"
status: "refuted"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-age-mask"]
enables: ["oracle-age-audit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_mask.py", "command": "python scripts/experiments/age_mask.py", "last_exit_code": 0}]}
extension_hooks: []
---

# A live mask saves at most a constant divided by the delivery floor

**Refuted at Target 2, stage 2a.** Consider the conjecture that a constant $c$ independent of rank and network size bounds the price premium of queues over a sender seeing the current mask by $c/(s_*\rho)$ at every feasible delivery floor $\rho$. Even independent fair bits violate this on disjoint routes. With full-support correlated bits the conjecture fails at rank one as well.

Switching from the failed rank-independent coefficient to a conditional success floor costs one revision on F, leaving two. Use the [mask comparison](../proofs/age-mask.md) with saturated sources, optional idling, free changes, automatic retries, unit buffers and terminal drain. The mask is available **before the first slot** to the informed sender. The [redraw notification](../proofs/return-flag.md) after the first slot supplies much less information. The independent-bit notification theorem remains valid. Throughout $b\ge2$ is fixed, $r\to0$ and $Er\to\infty$ on each fixed instance before growing the family.

## Independent bits require linear growth in rank

Take $m$ separate two-hop paths, one per source, with common independent live probability $s$ on each fresh draw. This realizes the free matroid. Live observation costs two attempts per delivery by admitting only on working routes. A queue sender has limiting price at least $2+(1-s)/s$ by the [omission identity](../proofs/matching-queue.md). Using all paths whenever vacant attains that price and rate $Y=sm$. Thus at capacity

$$
 \Delta(Y)=\frac{1-s}{s},\qquad
 c\ge sY\Delta(Y)=s(1-s)m.
$$

At $s=1/2$ this is $m/4$. Any fixed fraction of capacity gives the corresponding fraction of the obstruction. Even with a redraw flag after opening the omission identity still applies. At any fixed length $h>2$, append reliable private links traversed in the same forward sweep. Each price rises by $h-2$, with identical gap. The [independent-route argument](../proofs/age-mask.md) also permits all $h-1$ downstream links to be random with product reliability $s$.

## Correlation can force linear growth even at rank one

Give one source $d\ge2$ relay choices. On each draw choose uniformly one working label with probability $1/4$, uniformly one blocked label with probability $1/4$, and independent fair bits with probability $1/2$. This law has full support, all marginals $1/2$ and $Y=1-2^{-d-1}$. At every floor,

$$
 \Delta(\rho)\ \ge\ \frac{d-1}{2\rho}\big(\rho-Y+1/4\big)_+ .
$$

In particular $\Delta(Y)\ge(d-1)/(8Y)$ and $c\ge(d-1)/16$. Marginals alone cannot supply the positive conditional probability used in the [upper bound](../proofs/age-mask.md) uniformly in $d$.

Fix a slot, the draw dates, the history before the most recent draw and the private tape. Condition on the uniformly one-working component. Simulate the sender on the all-blocked continuation through this slot. Order labels by their first actual exit test, including all initial resident retries. Break ties deterministically and append the untested labels. Let $K$ be the number tested. The sole working label has a uniform position $J$ in this order. Its outcome cannot affect the observations before its first test.

A live admission in the scored slot requires $J\le K$. Every one of the first $\min(J-1,K)$ labels was tested and failed by this slot, and still attempts in this slot. This includes a first failure made in the slot itself. Consequently conditional mean failures satisfy

$$
 \frac1d\sum_{j=1}^d\min(j-1,K)
 =\frac{K(2d-K-1)}{2d}
 \ \ge\ \frac{d-1}{2}\frac Kd
 \ \ge\ \frac{d-1}{2}\Pr(\text{live admission in this slot}).
$$

The other mixture components together supply at most $Y-1/4$ live admissions per slot in unconditional expectation. Blocked admissions contribute at most $d(1+(E-1)r)/(bE)$ per slot. Thus at limiting rate $y$, failures obey $f\ge(d-1)(y-Y+1/4)_+/2$. Divide by $y$ and use monotonicity of this lower bound on the ratio for $y\ge\rho$. No claim about a particular search order is needed. The [exact replay](../../scripts/experiments/age_mask.py) also computes the optimal endpoint failures for $2\le d\le8$ by the symmetric quota formula.

## Connected nodes

- Uses [What a live mask saves over queues](../proofs/age-mask.md)
- Enables [What was checked in the age and feedback cycle](../oracles/age-audit.md)
- [Research index](../../INDEX.md)

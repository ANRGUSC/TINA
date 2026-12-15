---
id: "sea-age-cycles"
title: "One cycle controls all finite horizons"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-matching-held"]
enables: ["proof-age-payoff", "proof-age-receipt"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/AgeCycles.lean", "theorems": ["Routing.AgeCycles.join", "Routing.AgeCycles.splitAtVertex", "Routing.AgeCycles.splitAtTime", "Routing.AgeCycles.countDistinct", "Routing.AgeCycles.erase", "Routing.AgeCycles.edgeSum", "Routing.AgeCycles.upper", "Routing.AgeCycles.tightPrefix", "Routing.AgeCycles.copies", "Routing.AgeCycles.lower", "Routing.AgeCycles.closed", "Routing.AgeCycles.bestInt", "Routing.AgeCycles.meanTrans", "Routing.AgeCycles.bestRatio", "Routing.AgeCycles.shortLoop", "Routing.AgeCycles.run", "Routing.AgeCycles.maximum", "Routing.AgeCycles.finiteHorizon"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["H83"]
---

# One cycle controls all finite horizons

Consider a directed graph with $N\ge1$ vertices, finitely many edges and at least one outgoing edge per vertex. Each edge earns a reward in $[0,B]$. Write $W(P)$ for the total reward of a walk and $|P|$ for its length in edges. Define

$$
g=\max_{C\text{ closed},\ 1\le |C|\le N}\frac{W(C)}{|C|}.
$$

This is the maximum over **all** nonempty closed walks. Choose any maximizing walk $C$ in the displayed search. For every $L\ge0$,

$$
 W(P)\le Lg+(N-1)B \quad\text{for every walk of length }L,
 \qquad
 W(C^{\infty}_{[0,L)})\ge Lg-(N-1)B.
$$

The second walk starts on $C$ and follows its first $L$ edges under repetition. An arbitrary initial state need not reach $C$. Two isolated self-loops with rewards zero and one already show why the starting point matters.

## Proof

Following any $N$ edges visits $N+1$ vertices with repetition, so the finite search is nonempty. Measure the excess of a walk by $W(P)-g|P|$. Scan backwards, keeping a suffix with no repeated vertex. When prepending an edge would repeat its source, erase the portion from that source to its next occurrence. This portion is closed and has at most $N$ edges. Its excess is nonpositive by the definition of $g$. Erasure preserves both endpoints and can only increase the excess.

At most $N-1$ edges remain, each contributing at most $B$. This proves the upper estimate. A closed walk reduces to the empty walk, proving the claim about arbitrary closed walks. For the lower estimate, finish the repeated walk at a cycle boundary after at least $L$ steps. The whole walk has zero excess. The remaining suffix has excess at most $(N-1)B$, so the first $L$ steps have excess at least $-(N-1)B$.

A chain of $N-1$ edges paying $B$ followed by a zero self-loop attains the upper error at $L=N-1$. Thus the dependence on the number of states cannot be reduced in general.

## Using the graph with hidden masks

For a fixed posterior, let a vertex record the state that would occur under each possible constant mask. Each edge applies one common action in every coordinate. Its reward is the posterior mean of the coordinate rewards. A fixed action word then traces one walk. The upper estimate holds for every word, and averaging preserves it. Repetition of the maximizing actions achieves the lower estimate from their chosen product state. Transferring this statement to actual initial buffers and controlling changes of mask require separate arguments.

[AgeCycles.lean](../../lean/Sea/AgeCycles.lean) proves the finite graph result in `finiteHorizon`. Scale rational edge rewards by a common denominator. For a mean $p/q$, the comparison in `erase` uses $qW(P)-p|P|$. The more general `upper` and `lower` allow signed integer rewards when each scaled excess $qw-p$ is at most a common $D\ge0$. The error in scaled units is then $(N-1)D$. The existence proof in `maximum` maximizes the integer total separately at each length and compares the winners by cross multiplication. The argument above covers real edge rewards on a finite graph. Constructing the graph from physical actions lies outside the formalization.

## Connected nodes

- Uses [The full cost and delivery boundary for a held matching on any bipartite graph](../proofs/matching-held.md)
- Enables [An age–capacity theorem for scheduled networks with finite storage](../proofs/age-payoff.md)
- Enables [Delayed departure counts cap the effective age of every report](../proofs/age-receipt.md)
- [Research index](../../INDEX.md)

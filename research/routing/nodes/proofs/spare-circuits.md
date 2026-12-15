---
id: "proof-spare-circuits"
title: "One spare on a graph"
state: "S1"
track: "sea"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-spare", "proof-matching-queue"]
enables: ["proof-spare-count", "proof-spare-side", "proof-spare-biased", "proof-spare-plateau", "anchor-multi", "proof-multi-cross", "proof-multi-graph", "proof-multi-alarm", "proof-multi-mixed", "proof-return-flag", "proof-return-unequal"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/circuits.py", "command": "python scripts/experiments/circuits.py", "last_exit_code": 0}]}
extension_hooks: []
---

# One spare on a graph

Consider saturated sources, free matching changes, independent common-$s$ exits on each joint redraw and a total delivery floor. Remove isolated relay labels. For a set of usable relays $U$ call $S\subseteq U$ independent if some matching covers it. Let $d=|U|$ and let $m$ be the maximum matching size.

**The relay sets determine the aggregate problem exactly.** A first hop to an occupied relay costs one rejection and has no effect on its automatic retry. Delete such hops, internally simulating them if the policy remembers them. A remaining action is any independent set of vacant labels. Given one such set, choose a matching to it, deleting extra edges. Different actions can use different sources on the same relay. This preserves every admission, retry, recovery and observation, on each mask path. It also preserves the first-slot information constraint. Source rates and switching costs would require more than the relay sets.

## A single circuit

The independent sets form the transversal matroid on the relay side. Heredity follows by deleting edges. If two independent sets have different sizes, compare matchings onto exactly those sets. The symmetric difference has an alternating path with one extra edge of the larger matching. Flipping it augments the smaller set by a relay from the larger one while preserving every earlier covered relay. Thus each independent set extends to a basis of size $m$.

Suppose $d=m+1$. Define
$$
 Q=\{i\in U: U\setminus\{i\}\text{ is matchable}\},\qquad c=|Q|.
$$
At least one basis exists. If $c=1$, its unique omitted label could never be covered by a basis, contradicting extension of the singleton. Since every basis omits exactly one member of $Q$, a set is independent precisely when it misses at least one member of $Q$. Hence $Q$ is the unique minimal dependent set, or circuit. The other $d-c$ labels are coloops, each present in every basis. For every mask $X$,
$$
 M(X)=|X|-\mathbf1_{Q\subseteq X},
 \qquad \mathbb E M(X)=ds-s^c=sm+s-s^c.
$$

Thus the whole graph acts like $K_{c-1,c}$ together with $d-c$ unconstrained relay lanes **on the same redraw clock**. If every usable relay is dispensable, this is exactly $K_{m,m+1}$ at every horizon, even without revealing any redraws. For example $AB,BC$ covers each pair and has $c=3$. The graphs $AB,C$ and $ABC,C$ have $c=2$, with C forced. Their capacity at $s=1/2$ is $5/4$ vs. $11/8$ for $AB,BC$.

## Which sums of prices are valid?

For any $d$, join labels occurring in a common circuit and take the connected components, keeping isolated vertices as singletons. A set is independent if and only if all its component restrictions are independent. Otherwise it contains a minimal dependent subset, entirely within one component. This direct sum can split even a connected bipartite graph. A component with more than one spare need not split further. For $K_{2,4}$ every triple is a circuit.

Let $\mathcal R_j^-$ and $\mathcal R_j^+$ denote component $j$'s attainable pairs of expected deliveries and attempts with no signals and with the redraw flag given after each opening slot, respectively. Use rejection-free actions. At each horizon, for Minkowski sums of pairs,
$$
 \sum_j\mathcal R_j^-\ \subseteq\ \mathcal R_{\rm graph}^-
 \ \subseteq\ \mathcal R_{\rm graph}^+\ =\ \sum_j\mathcal R_j^+ .
$$
For the lower inclusion, run the component policies ignoring each other, combine their independent sets and select a covering matching. Expectations add under a common clock. For the last equality, project any joint policy onto one component by simulating the others privately. Their masks are independent conditional on flags. Choose the full first action before generating their fresh masks, then use the released flag and fresh independent bits to simulate their queues. Continue in the same order. This reproduces the component law exactly. Without the side signal a change in another component's queue may reveal a redraw.

Whenever flagged lower bounds on costs and queue-only constructions agree componentwise, these inclusions give the exact limiting aggregate cost by minimizing the sum of component costs at a fixed total delivery rate. Equivalently use one common supporting slope. The statement also applies to individual supports where the two bounds agree. For the converse pass to a convergent subsequence of bounded component rates and costs. For attainment combine local policies along the same horizon sequence.

A coloop has minimum limiting cost $C y$ on $0\le y\le s$, where $C=2+(1-s)/s$. The marked-test identity in [the queue proof](matching-queue.md) gives the lower bound even with flags. A fixed active lane mixed with silence attains every point. Thus if the one-circuit cost on $[s(c-1),sc-s^c]$ is $C x+P_c(x)$ with a flagged converse, the graph cost on $[sm,sd-s^c]$ is
$$
 C y+P_c\big(y-s(d-c)\big).
$$
Indeed the premium vanishes below the base and is nondecreasing above it by convexity and nonnegativity, so take full service on the coloops first. This also holds for a certified supporting line touching two attainable points, on the interval between them. In particular, the straight-boundary test for one spare uses the **circuit size** $c$ in $b\le 1+s^{-c}$ whenever the complete-graph converse on that side allows flags. A strict improvement beyond the threshold extends by operating each coloop at full service. A no-flag converse for an isolated circuit alone would not justify translating a finer price curve past the break.

## Finite replay

The [graph calculator](../../scripts/experiments/circuits.py) enumerates every graph with one through three sources and one through five labeled relays, including isolates. It checks direct-sum feasibility for every subset on all 38,874 graphs. On 14,712 one-spare instances it independently computes every restricted matching rank and the coefficients giving the expected loss $s^c$. Circuit sizes 2, 3 and 4 occur 4,134, 4,524 and 6,054 times. These finite checks illustrate the structural argument. They do not compare hidden-clock policies.

## Connected nodes

- Uses [When does a first-slot wait save attempts?](../../anchors/spare.md)
- Uses [Exactly which source rates cost three attempts on a graph?](matching-queue.md)
- Enables [What a relay test costs when only one label can be spared](spare-count.md)
- Enables [What a fixed relay tells the competing sources](spare-side.md)
- Enables [Exact price on every bipartite graph with one spare relay](spare-biased.md)
- Enables [At a finite report age, stale information stops saving transmissions](spare-plateau.md)
- Enables [What can one group learn from another group's retries?](../../anchors/multi.md)
- Enables [A joint advantage before one mean redraw interval on any matching graph](multi-cross.md)
- Enables [An exact certificate for hidden changes on a matching graph](multi-graph.md)
- Enables [How much can a whole graph gain from being told that interference changed?](multi-alarm.md)
- Enables [Which delays actually cost throughput?](multi-mixed.md)
- Enables [How much can perfect change notifications save on an arbitrary graph?](return-flag.md)
- Enables [An exact price criterion with unequal exit probabilities](return-unequal.md)
- [Research index](../../INDEX.md)

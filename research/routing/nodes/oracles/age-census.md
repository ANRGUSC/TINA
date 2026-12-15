---
id: "oracle-age-census"
title: "When can one choice serve every completion?"
state: "S3"
track: "oracle"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-16"
updated: "2026-12-16"
depends_on: ["proof-multi-mixed", "friction-age-circuit"]
enables: ["proof-age-structure", "sea-age-rank", "proof-age-refresh", "oracle-age-robust", "causeway-age"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/age_census.py", "command": "python scripts/experiments/age_census.py", "last_exit_code": 0}]}
extension_hooks: []
---

# When can one choice serve every completion?

The [census](../../scripts/experiments/age_census.py) tests every current and stale split of every nonempty deletion-closed family on at most six labelled elements. It includes loops, the family allowing only idling and the empty ground set. The void family would forbid idling and leave the maximization undefined.

Of 501,260,001 labelled splits, **55,762,378 are free**. The [circuit test](../proofs/multi-mixed.md) detects a genuine loss every time it fires but misses **8,654,245** losses. The smallest misses are the three labellings of the [conflict star](../friction/age-circuit.md) with both leaves stale. The common-choice and rank tests below agree with direct optimization throughout.

| Labels | Classes | Labelled families | Splits | Free | Loss detected by a circuit | Loss missed |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 1 | 0 | 0 |
| 1 | 2 | 2 | 4 | 4 | 0 | 0 |
| 2 | 4 | 5 | 20 | 19 | 1 | 0 |
| 3 | 9 | 19 | 152 | 120 | 29 | 3 |
| 4 | 29 | 167 | 2,672 | 1,323 | 1,183 | 166 |
| 5 | 209 | 7,580 | 242,560 | 55,232 | 172,463 | 14,865 |
| 6 | 16,352 | 7,828,353 | 501,014,592 | 55,705,679 | 436,669,702 | 8,639,211 |
| Total | 16,606 | 7,836,127 | 501,260,001 | 55,762,378 | 436,843,378 | 8,654,245 |

The circuit test is exact for every split in all 4,305 labelled matroids and in 3,846,664 other families. It fails on at least one split in each of the remaining 3,985,158 families. For example, the family with maximal sets $abc,ad,bd,cd$ fails augmentation from $ad$ toward $abc$. Its circuits $abd,acd,bcd$ cover every pair, so the test is exact.

## Two rank equalities at one observation

Let $U$ be stale, let $Z$ be the live subset of the current labels, and let $T\subseteq U$ be the stale labels that actually work. A feasible action $A$ earns $|A\cap(Z\cup T)|$. Write $R(S)$ for the largest size of a feasible subset of $S$. By deletion closure this is the best payoff when the live set is $S$.

A held action attains the mean live optimum exactly when it attains that optimum on every completion of positive conditional probability. Indeed, each completion contributes a nonnegative regret. Randomizing cannot reduce the minimum expected regret. With full support, all $T\subseteq U$ must be served by one action at this $Z$.

Define $D=\{i\in U\mid R(Z\cup\{i\})>R(Z)\}$. A common optimal action exists exactly when

$$
R(Z\cup D)=R(Z)+|D|,
\qquad
R(Z\cup(U\setminus D))=R(Z).
$$

**Necessity.** The empty completion forces the action to contain $R(Z)$ live current elements. Singleton completions then force it to contain exactly the elements of $D$ among the stale labels. Its scores on $D$ and $U\setminus D$ give the two equalities.

**Sufficiency.** By the first equality a largest feasible subset of $Z\cup D$ consists of $R(Z)$ elements of $Z$ together with all of $D$. This choice earns $R(Z)+|D\cap T|$ for every $T$. By the second equality, removing $D\cap T$ from any feasible subset of $Z\cup T$ leaves at most $R(Z)$ elements. Hence the choice attains rank on every completion.

Equivalently, $T\mapsto R(Z\cup T)$ is modular on $U$. Its increments are zero or one, so modularity gives precisely $R(Z)+|D\cap T|$. The stronger identity $R(Z\cup T)=R(Z)+R(T)$ would exclude even two conflicting labels, one current and one stale. There it suffices to take the current label whenever live and the other otherwise.

## From a local check to a test for the whole split

If every $Z$ and $T$ has positive probability, the split is free exactly when all these restrictions are modular. Equivalently, each pair $i,j\in U$ must have

$$
R(S\cup\{i,j\})-R(S\cup\{i\})-R(S\cup\{j\})+R(S)=0
$$

for every set $S$ omitting both. Indeed, removing the stale labels from $S$ one at a time then leaves the increment of $i$ unchanged. Conversely each displayed difference lies inside a single restriction with $Z=S\setminus U$.

A circuit containing $i,j$ gives difference $-1$ on deleting them from the circuit. Both signs can also occur without a common circuit. The star gives $+1$ at the live centre. For interference along the path $i,a,b,j$, with consecutive vertices in conflict, the four ranks on the background $\{a,b\}$ are $1,2,2,2$ in order of adding neither, $i$, $j$, both. This gives $-1$ for the endpoints.

These are tests of a single observation experiment. Full support lets the fair census decide the zero-loss pattern for other full-support laws. For a posterior with missing completions only the supported ones constrain the action. Applying a test to a limiting observation process requires a separate argument about the probabilities of the relevant histories.

## How to replay the census

```sh
python scripts/experiments/age_census.py
python scripts/experiments/age_census.py --record age-census.jsonl.gz
```

The program generates one representative per isomorphism class. For a distinguished last label, a family splits into a deletion and the family of sets that remain feasible on adding that label. The latter can be any deletion-closed subfamily of the former, including the void subfamily. Choose the last label among those belonging to the fewest feasible sets. After relabelling its deletion to the recursive representative, enumerating all such subfamilies still reaches every class. Sorting labels by their incidence counts and trying all ties gives a canonical list of maximal feasible sets. The number of orders giving that list is the automorphism count. Weight each representative by $n!$ divided by that count. The program independently counts all labelled pairs of slices to check the total for each $n$.

For each representative, the program scores every maximal action on all live sets. Smaller actions can be extended without losing hits on any live set. The fair loss numerator for a split is

$$
\sum_{Z\subseteq U^c}\left(
\sum_{T\subseteq U} R(Z\cup T)
-\max_A\sum_{T\subseteq U}|A\cap(Z\cup T)|
\right).
$$

The code separately intersects the optimal action sets over completions and checks both rank equalities at all 11,974,030 representative observations. It tests pair differences and circuits over 1,053,773 representative splits and checks augmentation directly on each family.

The optional file has one JSON line per representative. Omit the `.gz` suffix for plain text. The fields `n`, `facets`, `multiplicity` and `matroid` describe the family, with label zero the low bit. The lists `free` and `missed` contain stale masks. Entry $U$ of `gap_numerators` gives the displayed numerator with denominator $2^n$. The default summary includes a SHA-256 digest of the uncompressed lines so both commands can be compared.

## Connected nodes

- Uses [Which delays actually cost throughput?](../proofs/multi-mixed.md)
- Uses [The circuit test suffices for every deletion-closed family](../friction/age-circuit.md)
- Enables [When dated reports determine capacity](../proofs/age-structure.md)
- Enables [Four ranks witness a strict information loss](../sea/age-rank.md)
- Enables [Which reports should be refreshed?](../proofs/age-refresh.md)
- Enables [Which comparisons survive paid signalling, receipts and short runs?](age-robust.md)
- Enables [When do two stale reports cost a delivery?](../../causeways/age.md)
- [Research index](../../INDEX.md)

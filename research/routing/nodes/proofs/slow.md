---
id: "proof-slow"
title: "An old third report can move the limiting crossing"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 3
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-growing", "proof-visibility", "proof-segments"]
enables: ["causeway-rare", "oracle-rare-audit", "proof-slow-limit"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/slow.py", "command": "python scripts/experiments/slow.py", "last_exit_code": 0}]}
extension_hooks: []
---

# An old third report can move the limiting crossing

Sort the three report ages as $a\le b\le d$ on lanes $i,j,k$,
with A initially installed. Use the [growing-age comparison](growing.md)
and its length
$$
 \ell=2a+b+\tfrac38(b-a)\mathbf1_{A\ne i}
               +\tfrac{11}{32}(d-b)\mathbf1_{A=k}.
$$
For $x\ge0$ put
$$
 g(x)=\max\{0,5e^{-x}-3e^{-13x/16}\},
 \qquad \alpha_E=\frac{d-b}{E\ell}.
$$
For each $\alpha\ge0$ let $C(\alpha)$ solve $15C=3+g(\alpha C)$.
If $\ell\to\infty$, then **without any further restriction on $d$**,
$$
 \boxed{E\ell(1-p_E)=C(\alpha_E)+O(1/\ell+1/E).}
$$
The function $C$ decreases from $1/3$ to $1/5$, reaching $1/5$
at $\alpha=(80/3)\log(5/3)$ and staying there. The formula also
covers oscillating age ratios. For example, if A and B have common
age $b\to\infty$, then $Eb(1-p_E)$ tends to $1/9$ when $d=o(Eb)$
and to $1/15$ when $d/(Eb)\to\infty$.

The effect comes from the initial buffers. When both fast exits are
down, the third is the only possible live choice. Trying the two fast
lanes first adds four losses if that third exit works, but saves two
if all three fail. The decision changes at a conditional all-dead
probability of $2/3$.

## What the long monitoring history reveals

Take $E\ge3$, $0\le c\le3/8$, $r=1-p=c/(E\ell)$ and
$n=d-b$. First consider $A\in\{i,j\}$ and $n\ge E-1$.
At epoch zero the fast pair is known up to date $-b$ and the whole
mask up to $-d$. Use two experiments.

* For an attainable upper bound ignore all later reports of $k$.
  The last complete mask relevant to the initial decision is $n$
  steps before date $-b$.
* For a lower bound grant the held controller all reports of $k$
  that would arrive during traffic, before its first command. The
  last such date is $-d+E-1\le-b$. This shortens the unknown part
  of the history to $n'=n-E+1$ steps. The grant reveals no draw
  after date $-b$.

Write $m$ for either length. Consider the information through date
$-b$ in that experiment, including the two fast bits on every date
since the last complete mask. Denote the live subset of the fast
pair at $-b$ by $U$. If $U$ is empty, let $x$ be the conditional
probability of a completely dead mask at that date.

A change in the observed pair certifies a redraw. At such a change
the missing bit has the stationary distribution conditional on the
new pair. Subsequent copies or redraws preserving the pair keep that
conditional law. Thus $x=1/6$ if any pair change occurred. If the pair
has stayed empty throughout, its one-step persistence probability is
$q=p+6r/32=1-13r/16$. Conditional on this observation the boundary
copied with probability $p/q$, otherwise it redrew from the law
restricted to that empty pair. Therefore
$$
 x=\frac16+\left(\mathbf1_{\text{last complete mask dead}}-\frac16\right)
                   (p/q)^m .
$$
Older reports add no information by the Markov property.

## The value with no subsequent flag

Let $N$ count the flags from $-b+1$ through $E-1$. Write
$M=E+b-1$ and $\eta=Mr$. Conditional on $N=0$ the mask at $-b$
persists until traffic ends. In the enhanced experiment even the last
report of $k$ is already known. In the restricted experiment it is
ignored. Thus conditional on the preexisting information and the
private seed, all commands on this path are fixed. As before, subtract
three losses per dead epoch.

When $U$ is nonempty, stay on A if live and otherwise change to a
working fast lane. This attains the frozen minimum. When $U$ is
empty, let $v$ count the distinct fast lanes tried at any time.
On a dead mask storage saves at most $1+v$. If only $k$ works, each
first trial of a fast lane loses at least two offers, and the first
installation of $k$ loses one. A sequence never trying $k$ loses at
least $3E-2\ge5$. Thus the conditional centered loss is at least
$$
 (1-x)(1+2v)-x(1+v)=1-2x+v(2-3x).
$$
Both endpoints $v=0,2$ are attained by trying those fast lanes once
each before settling on $k$. Use both when $x>2/3$.

Always choosing $k$ on the empty pair gives overall centered loss
$14/32$, since one admission saves a drop on a dead mask and it pays one
switch whenever A fails on a nonempty mask. The improvement from the
extra trials is $(6x-4)_+$ and can be positive only if the last
complete mask was dead and the fast pair has stayed empty since.
This event has probability $q^m/32$. Consequently the minimum on the
unchanged path, in units of $1/32$, is exactly
$$
 14-g_m,\qquad g_m=(5p^m-3q^m)_+ .
$$

## Charging subsequent redraws

Write $R_E,Q_E$ for the optimal losses and $B$ for three times the
number of dead traffic epochs. The same comparison as for
[growing ages](growing.md) now gives
$$
 X_{n'}-6\eta\le R_E-\mathbb E B\le X_n+18\eta,
 \qquad X_m=\frac{(14-g_m)p^M+15c p^{M-1}}{32}.
$$
Here is why shortening the interval of flags preserves those estimates.

1. Given exactly one flag after $-b$, a new mask is hidden for the
   first $a$ epochs and only $i$ is visible for the next $b-a$.
   Conditional on the flag date, the new mask is independent of the
   history dated through $-b$, including all advance $k$ bits, and of
   the private seed. Any newer $i$ bits already visible at epoch zero
   are covered by the elapsed-time test above. For each traffic epoch
   the corresponding flag dates all lie in the
   shortened interval. The two miss weights are 15 and 5. An extra
   weight 10 in the second period is forced if A is $j$, both fast
   exits previously worked and A is retained throughout the unchanged
   path. Otherwise, if A was live and the controller departs from it,
   one setup on the unchanged path pays the premium. The comparison
   $3ErU(z)/32\le15c/6<p$ from the growing-age proof applies with
   $U(z)=10(b-a)$ on the two-live fast pair when $A=j$, zero otherwise.
   This pair has weight 6. There is no additional premium for the
   third bit. In particular the extra buffer trials on the empty
   fast pair are disjoint from the setup comparison. Multiplying by
   three losses per miss gives
   $3Er[15a+5(b-a)+60(b-a)\mathbf1_{A=j}/32]=15c$.
   Storage can reduce this lower bound by at most $6N$ on paths
   with $N\ge1$, including those with several flags.
2. For the upper bound use the frozen choice based on $U$, defaulting
   to $k$ when $U$ is empty. Detect a change only when a bit of $i$
   or $j$ dated strictly after $-b$ differs from its value in $U$.
   Include any such $i$ bits already reported at epoch zero. Earlier
   changes enter only the calculation of $x$. After detection use the
   first fast lane in age order whose latest report is good, or $k$
   if neither reports working. Override the first two
   proposals with the two fast trials only in the case $x>2/3$
   on the empty pair. The proposals achieve the displayed miss
   weights on a single flag and have no misses once both fast bits
   are current. The first three epochs and later working selections
   cost at most $14N$ beyond three times proposal misses when $N\ge1$,
   by the same count of report changes and mask changes. A miss
   requires a flag in the last $b$ boundaries, so the expected
   number on $N\ge2$ is at most $Eb(M-1)r^2$. Three times this
   is below $4\eta$ for $r>0$ and zero at $r=0$.

The queue rule has no monitoring input. Its centered optimum differs
from $17/32$ by at most $7\eta$, using the same frozen and run bounds.
Also $|g_n-g_{n'}|\le8(E-1)r$ by telescoping the powers. Thus
$$
 |32(R_E-Q_E)+3-15c+g_n|\le830\eta .
$$

## Uniform estimate and the zero

For all orders put $b'=\max(b,\text{age of A})$. In the cases left
out above, either $A=k$ or $d-b<E-1$, so
$E+d-1\le2(E+b'-1)$. The earlier growing-age bound and
$|g_n-2|\le8nr$ therefore give the last display with right side
$1660(E+b'-1)r$ for **every** order and horizon $E\ge3$.

For $0\le y\le1/2$,
$$
 0\le e^{-ny}-(1-y)^n
 \le e^{-ny}ny^2/(1-y)\le2y.
$$
Use $-\log(1-y)-y\le y^2/(1-y)$ and $1-e^{-u}\le u$.
Applying the bound to $r$ and $13r/16$ gives
$|g_n-g(nr)|\le16r$. As $nr=\alpha_E c$,
$$
 \left|32(R_E-Q_E)-\big(15c-3-g(\alpha_E c)\big)\right|
 \le1680(E+b'-1)r
 \le630\left(\frac1\ell+\frac{32}{11E}\right).
$$
The last inequality uses $b'/\ell\le32/11$.

The positive part defining $g$ decreases strictly while positive and
vanishes from $x=(16/3)\log(5/3)$ on. Hence $15c-3-g(\alpha c)$
increases at least 15 times as fast as $c$. It has a unique zero
in $[1/5,1/3]$, with the claimed endpoint behavior. At $3/8$ it
is at least $5/8$, so the finite crossing eventually belongs to
$[0,3/8]$ in the scaled variable. Evaluating the error estimate there
and dividing by 15 bounds the absolute error in the scaled crossing
by $42(1/\ell+32/(11E))$. No interchange of two age limits is needed.

## Posterior and numerical checks

[The independent enumeration](../../scripts/experiments/slow.py)
groups mask paths for five redraw probabilities and monitoring
lengths zero through four into 10,952 positive-probability
transcripts. At each transcript it checks all 81 four-epoch command
words for both possible fast installations. The cases include exact
ties at $x=2/3$. For a numerical check, successive Taylor sums of
orders 60 and 61 enclose each exponential below. The first omitted
terms decrease since the arguments are at most eight. Each integer
$h$ in the table certifies $h/10^{12}<C(\alpha)<(h+1)/10^{12}$.

| $\alpha$ | $h$ |
|---:|---:|
| 0 | 333333333333 |
| 1 | 291254131626 |
| 5 | 227504062795 |
| 10 | 205086597191 |
| 13 | 200535478551 |

## Connected nodes

- Uses [How the crossing moves when reporting delays grow with the horizon](growing.md)
- Uses [Which reports are enough to reverse the ranking?](visibility.md)
- Uses [One crossing at every horizon of at least two epochs](segments.md)
- Enables [When can a local sender lose more often and still deliver more?](../../causeways/rare.md)
- Enables [Independent replay and proof boundaries for the fifth cycle](../oracles/rare-audit.md)
- Enables [A limiting crossing with two fast reports and one slow report](slow-limit.md)
- [Research index](../../INDEX.md)

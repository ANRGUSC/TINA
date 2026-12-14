---
id: "direct-held-support"
title: "How much an extra held delivery costs"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["anchor-rate", "proof-epoch-memory", "sea-epoch", "proof-epoch-compare"]
enables: ["proof-rate-frontier"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/experiments/held_support.py", "command": "python scripts/experiments/held_support.py", "last_exit_code": 0}]}
extension_hooks: []
---

# How much an extra held delivery costs

**The support calculation gives a legal command at every report history.**
At price $\theta$, it minimizes $t-\theta y$ over all held programs, where
$y=\mathbb E Y$ and $t=\mathbb E T$. A second comparison chooses either
end of the minimizing face. These two programs can be mixed before
traffic starts. Neither sees the realized masks, queues or deliveries.

Use three-slot epochs, report ages $(1,2,3)$, A installed and empty
queues. At $E=3$ and copy probability $p=1$, the last edge has slope 5.

| Price and tie choice | $32y$ | $32t$ | Commands if all reports are zero |
|---|---:|---:|---|
| $5$, smaller $y$ | 266 | 547 | BBA |
| $5$, larger $y$ | 267 | 552 | BAC |

The extra packet on the all-dead mask needs a new resident one epoch
sooner. It adds five attempts there. On nonempty masks both programs
take a live route as soon as possible and keep it. At a floor of
$533/64$ deliveries a fair coin between the rows gives $t=1099/64$.
The supporting inequality $t-5y\ge -783/32$ proves optimality for the
ratio too, since $5-783/(32y)$ increases with $y>0$.

## The information available to the program

Use the [490-state controller](../proofs/epoch-memory.md). In the
calculator A, B, C have bits $4,2,1$ so that printed bits read in that
order. At epoch $j$ write $z,u,v,x$ for the masks at $j-3,j-2,j-1,j$.
The reported components are $z,u_{AB},v_A$. The state also stores the
installed lane and eight possible pre-offer queues, indexed by
$(u_C,v_B,v_C)$. A new report $(x_A,v_B,u_C)$ fixes the next state
once the command is chosen. Replaying every completion supplies the
new eight queue vectors indexed by $(v_C,x_B,x_C)$.

For $p=a/b$ let
$$
K(z,u)=32a\,\mathbf1_{z=u}+(b-a)w(u),\qquad D=32b,
\qquad m(s)=\sum_{u,v} K(z,u)K(u,v).
$$
The weights $w$ are 1 at the two constant masks and 5 elsewhere. The
sum uses only compatible completions. A common factor in $K,D$ can
be canceled. The last complete mask separates the newer innovations
from the past. The controller's actions reveal no hidden bits. Thus
each compatible triple $(u,v,x)$ has conditional mass
$K(z,u)K(u,v)K(v,x)/(D m(s))$ when $m(s)>0$. For a particular new
report leading to $s'$, summing over the remaining bits gives branch
mass $K(z,u)m(s')/(D m(s))$. Zero-mass states carry zero numerators,
including at $p=1$.

## One backward step

For each command $k$ and triple replay all three slots from its
actual queue entry. Count admissions $A$, rejections $J$ and failed
exits $F$, including retries during changes. Charge
$(A,2A+J+F)$, keeping the residents in place. The
[packet ledger](../sea/epoch.md) makes this exact for the single final
recovery. Let $C(s,k)$ sum those pairs with weights
$K(z,u)K(u,v)K(v,x)$. Set $V_0(s)=(0,0)$. With $n$ epochs left, form
$$
D^{n-1}C(s,k)+
\sum_{\text{new reports}}K(z,u)V_{n-1}(s').
$$
Both coordinates use denominator $m(s)D^n$. Choose a pair by the
price and desired tie direction, saving its command as well as the
pair $V_n(s)$. To get the cheapest delivery maximizer compare
$(-y,t)$ directly. Resolve any remaining tie in A, B, C order.
Backward induction gives the optimum because the current command is
common to all completions and continuation commands may depend on
the next report. Randomization averages the scores of deterministic
programs.

Average $V_E(s)$ over the 64 possible initial reports with weights
$w(z)/(32D^{E+2})$. The calculator merges states only when their
three commands have identical charge pairs and identical lists of
successor indices and weights. At $p=1/2$ this leaves 189 rows.
There are linearly many backups in $E$ with integers of growing
bit length.

## Replay

Run [held_support.py](../../scripts/experiments/held_support.py)
without arguments to check maximum deliveries and optimal pooled
pairs against the [separate solver](../proofs/compare.md) at
$p=0,1/2,23/24,1$. Its second check enumerates complete mask histories
for six two-epoch programs, feeds just the dated reports to each
program, counts actual attempts slot by slot and drains once.
To reproduce the second row of the table run

```sh
python3 scripts/experiments/held_support.py --epochs 3 --copy 1 --price 5 --side max --trace 000000 000 000
```

The initial six bits encode ABC at $-3$, AB at $-2$, A at $-1$.
Each update lists the three newly arriving bits in lane order.
The command for a given history can be recovered by specifying that
prefix alone. Omit the price for the cheapest delivery maximizer.

## Connected nodes

- Uses [When can a private coin save attempts?](../../anchors/rate.md)
- Uses [A finite controller can need arbitrarily old reports](../proofs/epoch-memory.md)
- Uses [What one held relay command costs](../sea/epoch.md)
- Uses [For these report ages, the fourth epoch changes the cost ranking](../proofs/compare.md)
- Enables [An exact finite optimizer for a required delivery rate](../proofs/rate-frontier.md)
- [Research index](../../INDEX.md)

---
id: "sea-relays"
title: "What can a sender know about the next relay?"
state: "S4"
track: "sea"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-14"
updated: "2026-12-14"
depends_on: ["anchor-five"]
enables: ["proof-pooled", "proof-feedback"]
refuted_by: []
artifacts: {"lean": [{"path": "lean/Sea/Relays.lean", "theorems": ["Relay.run_queue", "Relay.finish_counts", "Relay.shortest_min", "Relay.fresh_burst", "Relay.fresh_totals", "Relay.first_blocked", "Relay.stale_failures", "Relay.stale_losses", "Relay.sharp_losses"], "sorry_count": 0, "axioms_checked": true}], "python": []}
extension_hooks: ["Allow stale state to vary across consecutive bursts without resetting the queues."]
---

# What can a sender know about the next relay?

[Relays.lean](../../lean/Sea/Relays.lean) compares two observations on the
same hidden state. There are two empty relays of capacity $K\ge1$. During
$n$ slots exactly one last hop is blocked. Conditional on a sender's old
information the probability it is A is $p=a/(a+b)\le1/2$ for nonnegative
integer weights $a\le b$ of positive total. This condition makes A the
preferred first choice. Each slot has one reliable source transmission, then
one opportunity for each nonempty relay. Admission at a full relay loses the
packet **after** first-hop success. A blocked attempt retains its packet. At
recovery all residents get one successful attempt each.

A trace is a function from the blocked relay to a sequence of assignments.
A stale trace is constant across the two worlds. A fresh choice observes both
queue lengths after the preceding service, chooses the shorter and breaks
ties toward A. This is the neighbor ranking of backpressure for equal first-hop
rates and penalties when forwarding is eligible. There is no source gate here.
The working relay always ends a slot empty, so the state needs just one queue
length, for the blocked relay. The choice sees the two reported occupancies.
The first assignment to A either leaves a resident, revealing A is blocked,
or leaves both empty, in which case A remains a working choice.

`Relay.finish_counts` derives the following identities by induction on actual
assignments and recovery. Let $x_i$ count assignments to the hidden blocked
relay $i$, $F$ count failed relay attempts and $D$ count tail drops.

$$D=(x_i-K)^+,\quad Y=n-D,\quad T=n+Y+F.$$

For fresh feedback at most one packet is ever blocked, so $D=0$ and
$\mathbb E F=pn$. For a stale word with $x$ assignments to A, the expected
drop count is $p(x-K)^+ +(1-p)(n-x-K)^+$. At least $p(n-2K)^+$ is unavoidable.
Sending the excess above $K$ to A and up to $K$ to B attains that loss floor.
A blocked first choice retries all $n$ times. Whatever the first choice,
$\mathbb E F\ge pn$. These are conditional statements within one information
set. No independence across bursts or stationary queue distribution is needed.

## Connected nodes

- Uses [Five paired traces](../../anchors/ANCHORS.md)
- Enables [A second threshold for transmission efficiency](../proofs/pooled.md)
- Enables [Sharp delay thresholds with arbitrary later feedback](../proofs/feedback.md)
- [Research index](../../INDEX.md)

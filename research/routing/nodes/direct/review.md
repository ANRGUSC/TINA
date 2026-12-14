---
id: "direct-review"
title: "Calculate optimal switching with several reporting clocks"
state: "SD"
track: "direct"
status: "verified"
branch_budget_remaining: 2
created: "2026-12-15"
updated: "2026-12-15"
depends_on: ["proof-review", "oracle-calendar"]
enables: ["causeway-controller"]
refuted_by: []
artifacts: {"lean": [], "python": [{"path": "scripts/review.py", "command": "python scripts/review.py --self-check", "last_exit_code": 0}]}
extension_hooks: []
---

# Calculate optimal switching with several reporting clocks

Use the [review calculator](../../scripts/review.py) to evaluate the
[sequence of reviews](../proofs/review.md) or a [single hold](../proofs/reconfigure.md).
From the research directory, run any of the following with Python 3.
All calculations use the standard library.

```sh
python3 scripts/review.py
python3 scripts/review.py --flip 1/10 --fee 1 --holds 5 --ages 2
python3 scripts/review.py --flip 1/4 --fee 7/20 --holds 1,1 --ages 2,2
python3 scripts/review.py --flip 1/4 --fee 7/20 --holds 1,1 --ages 2,1
python3 scripts/review.py --flip 1/4 --fee 7/20 --holds 1,1 --start 12 --clock 2,0,0,1
python3 scripts/review.py --self-check
```

The default models five one-slot reviews, flip probability 1/10, price one
and age two. Starting in disagreement, the first action is to switch.
The optimal remaining expected cost is 283/125 (2.264). A single five-slot
hold costs 75759/31250 (2.424288) under the same assumptions.

## Inputs and reports

- Give the flip probability in the range 0 through 1/2 and a nonnegative
  fee in missed-service equivalents. Fractions and decimal strings are exact.
- Supply positive integer hold lengths, then either one age for all reviews
  or one nonnegative integer age per review. The first review defaults to
  slot 12. Timestamps must be nonnegative and nondecreasing.
- Alternatively, each `--clock` gives the period, phase, reporter-to-controller
  delay and controller-to-forwarder delay in slots. The first sample is at
  the phase. At time t, take the latest sample at or before t less both delays.
  The example clock yields timestamps 10 and 12, hence ages two and one.
  Repeat the option for multiple clocks observing **the same sign**. The
  newest usable timestamp wins. A clock still starting up contributes
  `null`. At least one clock must be available at every review.

## Reading the JSON

Each row gives a review time and the optimal remaining expected costs
`aligned_cost` and `opposed_cost` for a route that agrees or disagrees with
the reported working port. Rational outputs are exact strings. The two
`opposed_if_*` amounts include optimal decisions after the current choice.

- `hold_benefit` is the gross expected service advantage for this hold alone.
- `advantage` includes the future value of the installed route. At the
  supplied fee, switch on disagreement when this exceeds the fee. Equal
  values give a tie. `opposed_action` reports the result directly.
- `first_break_even_fee` is the largest common charge allowing a first
  switch on disagreement when the fee varies at **all** reviews. With ages
  two and one it is 1/3. At the supplied fee 7/20, the gross advantage is
  27/80, so the action is to stay. With ages two and two it is to switch.

Two complementary ports evolve independently of decisions. The report
schedule is fixed and the newest sign is sufficient. The charge is additive,
and there is zero terminal cost. The calculation omits queue overflow,
service blackouts, and observations revealed by route choice.

## Connected nodes

- Uses [Which future reviews change the decision now?](../proofs/review.md)
- Uses [Independent checks of holds, charges and forecast reversals](../oracles/calendar.md)
- Enables [What can an optimal controller recover from old reports?](../../causeways/controller.md)
- [Research index](../../INDEX.md)

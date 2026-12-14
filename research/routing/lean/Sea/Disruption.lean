import Sea.SwitchBudget

/-!
# One service opportunity lost per route change

The first port is chosen freely. Thereafter a request differing from
the installed port gets no service and installs the request for the
next slot. Before every request the controller has the preceding true
link identity, including after a change. This gives more information
than ACKs alone when no service occurred. A change counts as an idle
opportunity, not a failed transmission.
-/
namespace Forecast.Disruption

abbrev Plan := Nat → History → Bool

def execute (r : Plan) : Strategy := fun t h =>
  if t = 1 ∨ r t h = r (t-1) (prev h) then some (r t h) else none

theorem first (r : Plan) (h : History) : execute r 1 h = some (r 1 h) := by
  simp [execute]

theorem no_alternation (r : Plan) (n : Nat) (h : History) :
    allFlips (execute r) (n+2) 1 h ≠ allFlips ack (n+2) 1 h := by
  intro eq
  simp only [allFlips] at eq
  obtain ⟨start, tail⟩ := List.cons.inj eq
  have next := (List.cons.inj tail).1
  rw [first] at start
  change some (r 1 h) = some h.now at start
  have eq1 := Option.some.inj start
  change (if 2 = 1 ∨ r 2 (step h true) = r 1 h then some (r 2 (step h true))
    else none) = some (!h.now) at next
  split at next
  · rename_i allowed
    have same : r 2 (step h true) = h.now := (allowed.resolve_left (by decide)).trans eq1
    rw [same] at next
    cases h with | mk b bs => cases b <;> simp at next
  · contradiction

/-- With at least two services relevant to admissions, any setup rule
strictly loses to free ACK switching as soon as overflow is possible. -/
theorem drops_strict (s f k n : Nat) (hf : 0 < f) (hs : f < s) (r : Plan)
    (h : History) (live : k < n) (enough : 2 ≤ n) :
    queueMass s f n h ack (Routing.drops k) <
      queueMass s f n h (execute r) (Routing.drops k) := by
  unfold queueMass
  rw [drops_value, drops_value, ack_value]
  have diff : allFlips (execute r) n 1 h ≠ allFlips ack n 1 h := by
    rw [show n = n-2+2 by omega]
    exact no_alternation _ _ _
  exact Nat.mul_lt_mul_of_pos_left
    (flips_strict s f k hf hs _ n 1 h 0 (by omega) diff) (by omega)

/-- At first possible overflow all remaining opportunities must miss.
The two entries are optimal all-miss masses when the installed port
agrees or disagrees with the preceding truth, respectively. -/
def costs (s f : Nat) : Nat → Nat × Nat
  | 0 => (1, 1)
  | n+1 =>
    let q := costs s f n
    (f * q.2, min (s * q.2) (s * q.1 + f * q.2))

def matched (s f n : Nat) : Nat := (costs s f n).1
def blocked (s f n : Nat) : Nat := (costs s f n).2

theorem matched_step (s f n : Nat) :
    matched s f (n+1) = f * blocked s f n := rfl

theorem blocked_step (s f n : Nat) :
    blocked s f (n+1) = min (s * blocked s f n)
      (s * matched s f n + f * blocked s f n) := rfl

theorem ratio (s f n : Nat) (hs : f ≤ s) :
    f * blocked s f n ≤ s * matched s f n := by
  cases n with
  | zero => simpa only [show blocked s f 0 = 1 from rfl, show matched s f 0 = 1 from rfl,
                        Nat.mul_one] using hs
  | succ n =>
    rw [blocked_step, matched_step, Nat.mul_left_comm s f]
    exact Nat.mul_le_mul_left _ (Nat.min_le_left ..)

theorem stay_optimal (s f n : Nat) (hs : f ≤ s) (small : s ≤ 2*f) :
    blocked s f (n+1) = s * blocked s f n := by
  rw [blocked_step]
  apply Nat.min_eq_left
  have h := Nat.mul_le_mul_right (blocked s f n) small
  rw [Nat.mul_assoc] at h
  have := ratio s f n hs
  omega

theorem fixed_value (s f n : Nat) (hs : f ≤ s) (small : s ≤ 2*f) :
    blocked s f n = s^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stay_optimal s f n hs small, ih, Nat.pow_succ, Nat.mul_comm]

theorem double_bound (s f n : Nat) (large : 2*f ≤ s) :
    2 * matched s f (n+1) ≤ blocked s f (n+1) := by
  rw [matched_step, blocked_step]
  have h := Nat.mul_le_mul_right (blocked s f n) large
  rw [Nat.mul_assoc] at h
  have := ratio s f n (by omega)
  omega

theorem change_optimal (s f n : Nat) (large : 2*f ≤ s) :
    blocked s f (n+2) = s * matched s f (n+1) + f * blocked s f (n+1) := by
  rw [blocked_step]
  apply Nat.min_eq_right
  have h := Nat.mul_le_mul_right (blocked s f (n+1)) large
  rw [Nat.mul_assoc] at h
  have g := Nat.mul_le_mul_left s (double_bound s f n large)
  rw [Nat.mul_left_comm s 2] at g
  omega

theorem rule (s f n : Nat) (hs : f ≤ s) :
    blocked s f (n+1) =
      if 2*f < s ∧ 0 < n then s * matched s f n + f * blocked s f n
      else s * blocked s f n := by
  split
  · rename_i cond
    cases n with
    | zero => omega
    | succ n => exact change_optimal s f n (by omega)
  · rename_i cond
    by_cases low : s ≤ 2*f
    · exact stay_optimal s f n hs low
    have e : n = 0 := by omega
    subst n
    rw [blocked_step, show matched s f 0 = 1 from rfl, show blocked s f 0 = 1 from rfl,
      Nat.min_eq_left (Nat.le_add_right ..)]

def loss (s f k : Nat) (r : Plan) (n t a : Nat) (h : History) : Nat :=
  value s f (overflow k) (execute r) n t h a

/-- At the boundary any successful service makes all further drops
impossible. A disrupted slot instead retains both child histories. -/
theorem peel (s f k : Nat) (r : Plan) (n t a : Nat) (h : History)
    (edge : a+(n+1) = k+1) :
    loss s f k r (n+1) t a h =
      if t = 1 ∨ r t h = r (t-1) (prev h) then
        if r t h = h.now then f * loss s f k r n (t+1) (a+1) (step h true)
        else s * loss s f k r n (t+1) (a+1) (step h false)
      else s * loss s f k r n (t+1) (a+1) (step h false) +
           f * loss s f k r n (t+1) (a+1) (step h true) := by
  unfold loss
  rw [value]
  have short : a+n ≤ k := by omega
  by_cases avail : t = 1 ∨ r t h = r (t-1) (prev h)
  · have e : execute r t h = some (r t h) := if_pos avail
    rw [if_pos avail, e]
    cases h with
    | mk b bs =>
      cases b <;> cases u : r t _ <;>
        simp [miss, u, below_capacity s f k _ n (t+1) _ a short]
  · have e : execute r t h = none := if_neg avail
    rw [if_neg avail, e]
    rfl

def stateCost (s f n : Nat) (installed live : Bool) : Nat :=
  if installed = live then matched s f n else blocked s f n

theorem both_le (s f n : Nat) (hs : f ≤ s) (x b : Bool) :
    stateCost s f (n+1) x b ≤ s * blocked s f n := by
  unfold stateCost
  split
  · rw [matched_step]
    exact Nat.mul_le_mul_right _ hs
  · rw [blocked_step]
    exact Nat.min_le_left ..

/-- Lower bound from any installed route, even with arbitrary adaptive
requests and knowledge of each new identity after disrupted service. -/
theorem lower (s f k : Nat) (hs : f ≤ s) (r : Plan)
    (n t a : Nat) (h : History) (edge : a+n = k+1) (prior : 0 < t) :
    stateCost s f n (r t (prev h)) h.now ≤ loss s f k r n (t+1) a h := by
  induction n generalizing t a h with
  | zero =>
    unfold stateCost
    simp only [loss, value, overflow, show matched s f 0 = 1 from rfl,
      show blocked s f 0 = 1 from rfl, ite_self]
    omega
  | succ n ih =>
    have st : stateCost s f n (r (t+1) h) h.now ≤
       loss s f k r n (t+2) (a+1) (step h false) := ih (t+1) (a+1) (step h false) (by omega) (by omega)
    have fl : stateCost s f n (r (t+1) h) (!h.now) ≤
       loss s f k r n (t+2) (a+1) (step h true) := ih (t+1) (a+1) (step h true) (by omega) (by omega)
    rw [peel _ _ _ _ _ _ _ _ edge]
    simp only [show t+1 ≠ 1 by omega, false_or, Nat.add_sub_cancel]
    by_cases pick : r (t+1) h = h.now
    · rw [if_pos pick]
      have neq : r (t+1) h ≠ !h.now := by rw [pick]; cases h.now <;> decide
      rw [stateCost, if_pos pick] at st
      rw [stateCost, if_neg neq] at fl
      by_cases keep : r (t+1) h = r t (prev h)
      · rw [if_pos keep, stateCost, if_pos (keep.symm.trans pick), matched_step]
        exact Nat.mul_le_mul_left _ fl
      · have bad : r t (prev h) ≠ h.now := fun e => keep (pick.trans e.symm)
        rw [if_neg keep, stateCost, if_neg bad, blocked_step]
        exact Nat.le_trans (Nat.min_le_right ..)
          (Nat.add_le_add (Nat.mul_le_mul_left _ st) (Nat.mul_le_mul_left _ fl))
    · rw [stateCost, if_neg pick] at st
      apply Nat.le_trans (both_le s f n hs _ _)
      rw [if_neg pick]
      split
      · exact Nat.mul_le_mul_left _ st
      · exact Nat.le_trans (Nat.mul_le_mul_left _ st) (Nat.le_add_right ..)

theorem initial_lower (s f k : Nat) (hs : f ≤ s) (r : Plan) (h : History) :
    f * blocked s f k ≤ loss s f k r (k+1) 1 0 h := by
  rw [peel _ _ _ _ _ _ _ _ (by omega), if_pos (Or.inl rfl)]
  by_cases pick : r 1 h = h.now
  · have fl : stateCost s f k (r 1 h) (!h.now) ≤
        loss s f k r k 2 1 (step h true) := lower s f k hs r k 1 1 (step h true) (by omega) (by omega)
    have neq : r 1 h ≠ !h.now := by rw [pick]; cases h.now <;> decide
    rw [stateCost, if_neg neq] at fl
    rw [if_pos pick]
    exact Nat.mul_le_mul_left _ fl
  · have st : stateCost s f k (r 1 h) h.now ≤
        loss s f k r k 2 1 (step h false) := lower s f k hs r k 1 1 (step h false) (by omega) (by omega)
    rw [stateCost, if_neg pick] at st
    rw [if_neg pick]
    exact Nat.mul_le_mul hs st

/-- Choose the initial identity. For a persistent enough channel,
request the last identity until only one admission-relevant slot
remains. Otherwise stay on the installed route. -/
def target (s f k : Nat) : Plan
  | 0, h => h.now
  | t+1, h =>
    if t = 0 ∨ (2*f < s ∧ t < k) then h.now else target s f k t (prev h)

theorem target_first (s f k : Nat) (h : History) : target s f k 1 h = h.now := by
  simp [target]

theorem realizes (s f k : Nat) (hs : f ≤ s) (n t : Nat) (h : History)
    (edge : t+n = k+1) (prior : 0 < t) :
    loss s f k (target s f k) n (t+1) t h =
      stateCost s f n (target s f k t (prev h)) h.now := by
  induction n generalizing t h with
  | zero =>
    simp only [loss, value, overflow, stateCost, show matched s f 0 = 1 from rfl,
      show blocked s f 0 = 1 from rfl, ite_self]
    omega
  | succ n ih =>
    have st : loss s f k (target s f k) n (t+2) (t+1) (step h false) =
        stateCost s f n (target s f k (t+1) h) h.now :=
      ih (t+1) (step h false) (by omega) (by omega)
    have fl : loss s f k (target s f k) n (t+2) (t+1) (step h true) =
        stateCost s f n (target s f k (t+1) h) (!h.now) :=
      ih (t+1) (step h true) (by omega) (by omega)
    have choose : target s f k (t+1) h =
        if 2*f < s ∧ 0 < n then h.now else target s f k t (prev h) := by
      rw [target]
      simp only [show t ≠ 0 by omega, false_or, show (t < k) = (0 < n) by apply propext; omega]
    rw [peel _ _ _ _ _ _ _ _ edge, st, fl]
    have diff : h.now ≠ !h.now := by cases h.now <;> decide
    simp only [show t+1 ≠ 1 by omega, false_or, Nat.add_sub_cancel, stateCost,
      choose, matched_step, rule s f n hs]
    by_cases same : target s f k t (prev h) = h.now
    · simp only [same, ite_self, ↓reduceIte, diff]
    · by_cases adjust : 2*f < s ∧ 0 < n
      · simp only [if_pos adjust, ↓reduceIte, same, Ne.symm same, diff]
      · simp only [adjust, ↓reduceIte, same]

theorem initial_realizes (s f k : Nat) (hs : f ≤ s) (h : History) :
    loss s f k (target s f k) (k+1) 1 0 h = f * blocked s f k := by
  rw [peel _ _ _ _ _ _ _ _ (by omega), if_pos (Or.inl rfl), if_pos (target_first _ _ _ _),
    realizes s f k hs k 1 (step h true) (by omega) (by omega)]
  change f * stateCost s f k (target s f k 1 h) (!h.now) = _
  rw [target_first, stateCost, if_neg (show h.now ≠ !h.now by cases h.now <;> decide)]

/-- Exact minimum in k+2 physical slots with capacity k+1. Costs are
unnormalized. Divide by (s+f)^(k+2) for expected drops. -/
theorem optimum (s f k : Nat) (hs : f ≤ s) (h : History) (r : Plan) :
    queueMass s f (k+1) h (execute (target s f k)) (Routing.drops k) =
        (s+f) * (f * blocked s f k) ∧
    (s+f) * (f * blocked s f k) ≤ queueMass s f (k+1) h (execute r) (Routing.drops k) := by
  unfold queueMass
  rw [drops_value, drops_value]
  exact ⟨congrArg ((s+f) * ·) (initial_realizes s f k hs h),
    Nat.mul_le_mul_left _ (initial_lower s f k hs r h)⟩

def fixed (b : Bool) : Plan := fun _ _ => b

theorem fixed_tail (s f k n t : Nat) (b : Bool) (h : History)
    (edge : t+n = k+1) (bad : b ≠ h.now) :
    loss s f k (fixed b) n (t+1) t h = s^n := by
  induction n generalizing t h with
  | zero => simp only [loss, value, overflow, Nat.pow_zero]; omega
  | succ n ih =>
    have keep : fixed b (t+1) h = fixed b (t+1-1) (prev h) := rfl
    rw [peel _ _ _ _ _ _ _ _ edge, if_pos (Or.inr keep),
      if_neg (show fixed b (t+1) h ≠ h.now from bad),
      ih (t+1) (step h false) (by omega) bad, Nat.pow_succ, Nat.mul_comm]

theorem fixed_mass (s f k : Nat) (h : History) :
    queueMass s f (k+1) h (execute (fixed h.now)) (Routing.drops k) =
      (s+f) * (f * s^k) := by
  unfold queueMass
  rw [drops_value]
  change (s+f) * loss s f k (fixed h.now) (k+1) 1 0 h = _
  rw [peel _ _ _ _ _ _ _ _ (by omega), if_pos (Or.inl rfl),
      if_pos (show fixed h.now 1 h = h.now from rfl),
      fixed_tail s f k k 1 h.now (step h true) (by omega) (by
        change h.now ≠ !h.now
        cases h.now <;> decide)]

theorem blocked_one (s f : Nat) : blocked s f 1 = s := by
  rw [blocked_step, show blocked s f 0 = 1 from rfl, show matched s f 0 = 1 from rfl,
    Nat.mul_one, Nat.min_eq_left (Nat.le_add_right ..)]

theorem blocked_strict (s f k : Nat) (large : 2*f < s) :
    blocked s f (k+2) < s^(k+2) := by
  induction k with
  | zero =>
    rw [change_optimal s f 0 (by omega), matched_step, blocked_one,
        show blocked s f 0 = 1 from rfl, Nat.mul_one, Nat.pow_succ, Nat.pow_one,
        Nat.mul_comm s f, ← Nat.two_mul, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right large (by omega)
  | succ k ih =>
    rw [blocked_step, Nat.pow_succ, Nat.mul_comm (s^(k+2))]
    exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) (Nat.mul_lt_mul_of_pos_left ih (by omega))

/-- A fixed port minimizes drops at the boundary exactly in the small
capacity or low persistence cases. Equality at s = 2*f permits a tie. -/
theorem fixed_iff (s f k : Nat) (hf : 0 < f) (hs : f ≤ s) (h : History) :
    (∀ r : Plan, queueMass s f (k+1) h (execute (fixed h.now)) (Routing.drops k) ≤
      queueMass s f (k+1) h (execute r) (Routing.drops k)) ↔ k ≤ 1 ∨ s ≤ 2*f := by
  constructor
  · intro minimum
    by_cases small : s ≤ 2*f
    · exact Or.inr small
    left
    by_cases short : k ≤ 1
    · exact short
    have worse : blocked s f k < s^k := by
      rw [show k = k-2+2 by omega]
      exact blocked_strict s f _ (by omega)
    have lt := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left worse hf)
      (show 0 < s+f by omega)
    have e := minimum (target s f k)
    rw [fixed_mass, (optimum s f k hs h (fixed h.now)).1] at e
    omega
  · intro cond r
    have eq : blocked s f k = s^k := by
      rcases cond with short | small
      · cases k with
        | zero => rfl
        | succ k =>
          have e : k = 0 := by omega
          subst k
          rw [blocked_one, Nat.pow_one]
      · exact fixed_value s f k hs small
    rw [fixed_mass, ← eq]
    exact (optimum s f k hs h r).2

/-- Four slots, capacity three, with total mass 4^4 = 256.
The tuple lists drops, deliveries and charged attempts. -/
def exampleTotals (p : Strategy) : Nat × Nat × Nat :=
  let m := queueMass 3 1 3 ⟨false, []⟩ p
  (m (Routing.drops 2), m (Routing.delivered 2), m (Routing.attempts 2))

/-- Requesting the latest observed link even on the last slot has more
drops than free ACK switching, but fewer attempts per delivery. -/
theorem example_totals :
    exampleTotals ack = (4, 1020, 1276) ∧
    exampleTotals (execute (target 3 1 2)) = (24, 1000, 1320) ∧
    exampleTotals (execute (fixed false)) = (36, 988, 1380) ∧
    exampleTotals (execute (fun _ h => h.now)) = (28, 996, 1204) ∧
    1204 * 1020 < 1276 * 996 := by decide

end Forecast.Disruption

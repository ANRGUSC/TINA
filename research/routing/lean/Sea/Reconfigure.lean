import Sea.Forecast

/-!
# Reconfiguring a route at a periodic decision boundary

Exactly one of two ports works each slot. At the boundary the controller
knows an arbitrary history through a report of age d. One active port must
then be held for L slots. Switching away from the installed port costs an
additional C / Q missed-service equivalents, charged once. An actual outage
that suppresses transmissions or changes a queue needs a separate model.

For a probability interpretation assume f ≤ s, 0 < s + f, 0 < L and 0 < Q.
The unnormalized inequalities also make sense for zero mass. All sums use
the same continuations of the observed history, with no slot independence
assumption. Optimality is for this interval with no terminal route value.
-/

namespace Reconfigure

open Forecast

/-- The last covered time relative to the observation. -/
def horizon (d L : Nat) : Nat := d + (L - 1)

def mass (s f d L : Nat) : Nat := (s+f)^horizon d L

/-- Count the last L slots of a single realized history. At horizon d+L-1
these are exactly the slots d, d+1, ..., d+L-1. -/
def misses (a : Bool) : Nat → History → Nat
  | 0, _ => 0
  | n+1, w => misses a n (prev w) + miss (some a) w.now

/-- Append a slot and rescale all earlier terms by one further tree step. -/
def series (q : Nat) (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => q * series q g n + g n

private theorem sum_last (xs : List Nat) (x : Nat) :
    (xs ++ [x]).sum = xs.sum + x := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

private theorem scale_sum (xs : List Nat) (q : Nat) :
    (xs.map (q * ·)).sum = q * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

/-- A term at offset i carries the mass of its unused suffix. -/
theorem series_sum (q L : Nat) (g : Nat → Nat) :
    series q g L = ((List.range L).map fun i => q^(L-1-i) * g i).sum := by
  induction L with
  | zero => rfl
  | succ n ih =>
    rw [series, ih, ← scale_sum, List.map_map, List.range_succ, List.map_append,
      List.map_cons, List.map_nil, sum_last, Nat.succ_sub_one, Nat.sub_self,
      Nat.pow_zero, Nat.one_mul]
    congr 2
    apply List.map_congr_left
    intro i hi
    have lt := List.mem_range.mp hi
    dsimp only [Function.comp_apply]
    rw [show n - i = (n - 1 - i) + 1 by omega, Nat.pow_succ', Nat.mul_assoc]

def base (s f d L : Nat) : Nat :=
  series (s+f) (fun i => wrong s f (d+i)) L

/-- The expected advantage of the observed port over its opposite,
multiplied by the common mass. -/
def gain (s f d L : Nat) : Nat :=
  series (s+f) (fun i => (s-f)^(d+i)) L

theorem gain_sum (s f d L : Nat) :
    gain s f d L =
      ((List.range L).map fun i => (s+f)^(L-1-i) * (s-f)^(d+i)).sum :=
  series_sum _ _ _

private theorem prior_misses (s f d n : Nat) (h : History) (a : Bool) :
    tree s f (d+n) h (fun w => misses a n (prev w)) =
    (s+f) * tree s f (horizon d n) h (misses a n) := by
  cases n with
  | zero =>
    change tree s f (d+0) h (fun _ => 0) = (s+f) * tree s f _ h (fun _ => 0)
    rw [tree_const, tree_const, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ n =>
    rw [horizon, Nat.succ_sub_one, Nat.add_succ]
    simpa only [Nat.pow_one] using tree_omit s f (d+n) 1 h (misses a (n+1))

/-- No restriction on the exposed past, or on how the controller selected
its fixed port from that past. This counts misses on the full physical tree. -/
theorem held_exact (s f d L : Nat) (hs : f ≤ s) (h : History) (a : Bool) :
    tree s f (horizon d L) h (misses a L) =
      base s f d L + if a = h.now then 0 else gain s f d L := by
  induction L with
  | zero =>
    change tree s f _ h (fun _ => 0) = _
    simp [tree_const, base, gain, series]
  | succ n ih =>
    rw [horizon, Nat.succ_sub_one,
      show misses a (n+1) = (fun w => misses a n (prev w) + miss (some a) w.now) from rfl,
      tree_add, prior_misses, ih, fixed_exact s f (d+n) hs h (some a)]
    simp only [base, gain, series, excess]
    split <;> simp only [Nat.mul_add] <;> omega

/-- The disruption charge appears once per history, in Qths of a slot. -/
def cost (s f d L C Q : Nat) (h : History) (old a : Bool) : Nat :=
  tree s f (horizon d L) h fun w => Q * misses a L w + if a = old then 0 else C

theorem cost_exact (s f d L C Q : Nat) (hs : f ≤ s) (h : History) (old a : Bool) :
    cost s f d L C Q h old a =
      Q * base s f d L + (if a = h.now then 0 else Q * gain s f d L) +
      (if a = old then 0 else C * mass s f d L) := by
  unfold cost
  rw [tree_add _ _ _ _ (fun w => Q * misses a L w) (fun _ => if a = old then 0 else C),
      tree_scale, held_exact s f d L hs, tree_const, Nat.mul_add]
  split <;> split <;> simp [mass, Nat.mul_comm]

/-! ## The two-route threshold -/

def Best (value : Bool → Nat) (a : Bool) : Prop := ∀ b, value a ≤ value b

private theorem best_iff (value : Bool → Nat) (a : Bool) :
    Best value a ↔ value a ≤ value (!a) := by
  constructor
  · exact fun h => h _
  · intro le b
    cases a <;> cases b <;> first | exact Nat.le_refl _ | exact le

variable {s f : Nat}

theorem agreement (hs : f ≤ s) (d L C Q : Nat) (h : History) (old : Bool)
    (same : old = h.now) :
    cost s f d L C Q h old (!old) =
      cost s f d L C Q h old old + Q * gain s f d L + C * mass s f d L := by
  subst old
  rw [cost_exact s f d L C Q hs, cost_exact s f d L C Q hs]
  simp

theorem disagreement (hs : f ≤ s) (d L C Q : Nat) (h : History) (old : Bool)
    (diff : old ≠ h.now) :
    cost s f d L C Q h old (!old) + Q * gain s f d L =
      cost s f d L C Q h old old + C * mass s f d L := by
  have flip : (!old) = h.now := by cases old <;> cases e : h.now <;> simp_all
  rw [cost_exact s f d L C Q hs, cost_exact s f d L C Q hs]
  simp only [if_pos flip, Bool.not_eq_self, ↓reduceIte, if_neg diff]
  omega

/-- Staying is weakly optimal when the sample agrees or the disruption
is at least the entire expected service advantage. -/
theorem stay_optimal (hs : f ≤ s) (d L C Q : Nat) (h : History) (old : Bool) :
    Best (cost s f d L C Q h old) old ↔
      old = h.now ∨ Q * gain s f d L ≤ C * mass s f d L := by
  rw [best_iff]
  by_cases same : old = h.now
  · rw [agreement hs d L C Q h old same]
    exact iff_of_true (by omega) (.inl same)
  · have := disagreement hs d L C Q h old same
    rw [or_iff_right same]
    omega

/-- Switching is weakly optimal on disagreement at or below the threshold.
If both the information advantage and the price vanish, either route wins. -/
theorem switch_optimal (hs : f ≤ s) (d L C Q : Nat) (h : History) (old : Bool) :
    Best (cost s f d L C Q h old) (!old) ↔
      (old ≠ h.now ∧ C * mass s f d L ≤ Q * gain s f d L) ∨
      (C * mass s f d L = 0 ∧ Q * gain s f d L = 0) := by
  rw [best_iff, Bool.not_not]
  by_cases same : old = h.now
  · rw [agreement hs d L C Q h old same]
    simp only [same, ne_eq, not_true_eq_false, false_and, false_or]
    omega
  · have := disagreement hs d L C Q h old same
    rw [and_iff_right same]
    omega

theorem switch_strict (hs : f ≤ s) (d L C Q : Nat) (h : History) (old : Bool) :
    cost s f d L C Q h old (!old) < cost s f d L C Q h old old ↔
      old ≠ h.now ∧ C * mass s f d L < Q * gain s f d L := by
  rw [← Nat.not_le, ← best_iff, stay_optimal hs, not_or, Nat.not_le]

theorem tie_iff (hs : f ≤ s) (d L C Q : Nat) (h : History) (old : Bool) :
    cost s f d L C Q h old (!old) = cost s f d L C Q h old old ↔
      (old ≠ h.now ∧ C * mass s f d L = Q * gain s f d L) ∨
      (C * mass s f d L = 0 ∧ Q * gain s f d L = 0) := by
  by_cases same : old = h.now
  · rw [agreement hs d L C Q h old same]
    simp only [same, ne_eq, not_true_eq_false, false_and, false_or]
    omega
  · have := disagreement hs d L C Q h old same
    rw [and_iff_right same]
    omega

/-! ## Geometric gain, saturation, and boundary cases -/

theorem gain_succ (s f d L : Nat) :
    gain s f d (L+1) = (s+f) * gain s f d L + (s-f)^(d+L) := rfl

theorem mass_succ (s f d L : Nat) (hl : 0 < L) :
    mass s f d (L+1) = (s+f) * mass s f d L := by
  unfold mass horizon
  rw [Nat.succ_sub_one, show d+L = (d+(L-1))+1 by omega, Nat.pow_succ']

/-- The two expected miss counts in units of mass are (L-G)/2
and (L+G)/2, where G denotes the normalized gain. -/
theorem service_balance (hs : f ≤ s) (d L : Nat) :
    2 * base s f d L + gain s f d L = L * mass s f d L := by
  induction L with
  | zero => simp [base, gain, series]
  | succ n ih =>
    have step : base s f d (n+1) = (s+f) * base s f d n + wrong s f (d+n) := rfl
    calc
      _ = (s+f) * (2 * base s f d n + gain s f d n) +
          (2 * wrong s f (d+n) + (s-f)^(d+n)) := by
        rw [step, gain_succ, Nat.mul_add, Nat.mul_add (s+f)]
        ac_rfl
      _ = (s+f) * (n * mass s f d n) + (s+f)^(d+n) := by
        rw [ih, wrong_formula s f (d+n) hs]
      _ = _ := by
        have last : (s+f)^(d+n) = mass s f d (n+1) := rfl
        rw [last, Nat.succ_mul]
        cases n with
        | zero => simp
        | succ n => rw [mass_succ s f d (n+1) (by omega)]; ac_rfl

/-- The marginal benefit of one more slot is the persistence at its
own time. In normalized units this says G(L+1) = G(L) + ρ^(d+L). -/
theorem marginal (s f d L : Nat) (hl : 0 < L) :
    gain s f d (L+1) * mass s f d L =
    gain s f d L * mass s f d (L+1) + (s-f)^(d+L) * mass s f d L := by
  rw [gain_succ, mass_succ s f d L hl, Nat.add_mul]
  ac_rfl

/-- Exact division-free geometric identity. A normalization by
(s+f)^(d+L) gives (1-ρ) G(L) + ρ^(d+L) = ρ^d. -/
theorem geometric (hs : f ≤ s) (d L : Nat) :
    2*f * gain s f d L + (s-f)^(d+L) = (s+f)^L * (s-f)^d := by
  induction L with
  | zero => simp [gain, series]
  | succ n ih =>
    have split : 2*f + (s-f) = s+f := by omega
    calc
      _ = (s+f) * (2*f * gain s f d n) + (2*f+(s-f)) * (s-f)^(d+n) := by
        rw [gain_succ, Nat.add_succ, Nat.pow_succ, Nat.mul_add, Nat.add_mul (2*f) (s-f)]
        ac_rfl
      _ = _ := by rw [split, ← Nat.mul_add, ih, Nat.pow_succ]; ac_rfl

theorem saturation (hs : f ≤ s) (d L : Nat) :
    2*f * gain s f d L ≤ (s+f)^L * (s-f)^d := by
  rw [← geometric hs d L]
  exact Nat.le_add_right _ _

theorem finite_strict (hs : f < s) (d L : Nat) :
    2*f * gain s f d L < (s+f)^L * (s-f)^d := by
  rw [← geometric (Nat.le_of_lt hs) d L]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (Nat.sub_pos_of_lt hs))

/-- A single L-independent disruption test. With f positive, a cost of
at least ρ^d/(1-ρ) makes staying optimal for every nonempty interval. -/
theorem saturation_stay (hs : f ≤ s) (hf : 0 < f) (d L C Q : Nat) (hl : 0 < L)
    (expensive : Q * (s+f) * (s-f)^d ≤ C * (2*f) * (s+f)^d) (h : History) (old : Bool) :
    Best (cost s f d L C Q h old) old := by
  apply (stay_optimal hs d L C Q h old).mpr
  right
  have pos : 0 < (s+f)^d * (2*f) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  apply Nat.le_of_mul_le_mul_left _ pos
  have scale : (s+f)^d * (s+f)^L = (s+f) * mass s f d L := by
    unfold mass horizon
    rw [← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega
  calc
    _ = Q * (s+f)^d * (2*f * gain s f d L) := by ac_rfl
    _ ≤ Q * (s+f)^d * ((s+f)^L * (s-f)^d) :=
      Nat.mul_le_mul_left _ (saturation hs d L)
    _ = Q * ((s+f)^d * (s+f)^L) * (s-f)^d := by ac_rfl
    _ = Q * (s+f) * (s-f)^d * mass s f d L := by rw [scale]; ac_rfl
    _ ≤ C * (2*f) * (s+f)^d * mass s f d L := Nat.mul_le_mul_right _ expensive
    _ = _ := by ac_rfl

theorem gain_positive (s f d L : Nat) (hp : 0 < s+f) (hl : 0 < L)
    (info : d = 0 ∨ f < s) : 0 < gain s f d L := by
  cases L with
  | zero => omega
  | succ n =>
    rcases info with fresh | persist
    · subst d
      induction n with
      | zero => simp [gain, series]
      | succ n ih => exact Nat.add_pos_left (Nat.mul_pos hp (ih (by omega))) _
    · exact Nat.add_pos_right _ (Nat.pow_pos (Nat.sub_pos_of_lt persist))

theorem informative_switch (hs : f ≤ s) (hp : 0 < s+f) (d L C Q : Nat)
    (hl : 0 < L) (hq : 0 < Q) (info : d = 0 ∨ f < s) (h : History) (old : Bool) :
    Best (cost s f d L C Q h old) (!old) ↔
      old ≠ h.now ∧ C * mass s f d L ≤ Q * gain s f d L := by
  rw [switch_optimal hs]
  have := Nat.mul_pos hq (gain_positive s f d L hp hl info)
  exact or_iff_left (fun e => Nat.ne_of_gt this e.2)

/-- With no flips, the advantage is one full service per slot. -/
theorem frozen_gain (s d L : Nat) : gain s 0 d L = L * mass s 0 d L := by
  induction L with
  | zero => simp [gain, series]
  | succ n ih =>
    cases n with
    | zero => simp [gain, series, mass, horizon]
    | succ n =>
      rw [gain_succ, ih, mass_succ s 0 d (n+1) (by omega), Nat.succ_mul (n+1)]
      have eq : (s-0)^(d+(n+1)) = (s+0) * mass s 0 d (n+1) := by
        simp only [mass, horizon, Nat.succ_sub_one, Nat.add_succ, Nat.pow_succ', Nat.sub_zero, Nat.add_zero]
      rw [eq]
      ac_rfl

/-- With fair independent signs, an old sample has no value. -/
theorem fair_old (s d L : Nat) : gain s s (d+1) L = 0 := by
  induction L with
  | zero => rfl
  | succ n ih =>
    rw [gain_succ, ih, Nat.sub_self, Nat.zero_pow (by omega), Nat.mul_zero]

theorem fair_fresh (s L : Nat) (hl : 0 < L) : gain s s 0 L = mass s s 0 L := by
  cases L with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp [gain, series, mass, horizon]
    | succ n ih =>
      rw [gain_succ, ih (by omega), mass_succ s s 0 (n+1) (by omega), Nat.sub_self,
        Nat.zero_pow (by omega), Nat.add_zero]

/-! ## Five-minute illustrations

One slot is one minute. The report is two minutes old and contradicts
the installed port. These are illustrative transition weights.
-/

theorem example_gains :
    64 * gain 3 1 2 5 = 31 * mass 3 1 2 5 ∧
    15625 * gain 9 1 2 5 = 33616 * mass 9 1 2 5 ∧
    25 * gain 9 1 2 1 = 16 * mass 9 1 2 1 ∧
    128 * base 3 1 2 5 = 289 * mass 3 1 2 5 ∧
    31250 * base 9 1 2 5 = 44509 * mass 9 1 2 5 := by decide

/-- With a cost of one service, a five-minute commitment favors staying
at flip probability 1/4 and changing at 1/10. A one-minute commitment
at 1/10 favors staying. At the exact fast-chain threshold there is a tie. -/
theorem five_minutes (h : History) :
    cost 3 1 2 5 1 1 h (!h.now) (!h.now) < cost 3 1 2 5 1 1 h (!h.now) h.now ∧
    cost 9 1 2 5 1 1 h (!h.now) h.now < cost 9 1 2 5 1 1 h (!h.now) (!h.now) ∧
    cost 9 1 2 1 1 1 h (!h.now) (!h.now) < cost 9 1 2 1 1 1 h (!h.now) h.now ∧
    cost 3 1 2 5 31 64 h (!h.now) (!h.now) = cost 3 1 2 5 31 64 h (!h.now) h.now := by
  simp only [cost_exact 3 1 _ _ _ _ (by decide), cost_exact 9 1 _ _ _ _ (by decide),
    Bool.not_eq_self, Bool.eq_not_self, ↓reduceIte]
  decide

/-- The fast chain never justifies more than half a service of disruption,
regardless of the interval length or the currently installed port. -/
theorem fast_always_stay (L : Nat) (hl : 0 < L) (h : History) (old : Bool) :
    Best (cost 3 1 2 L 1 2 h old) old :=
  saturation_stay (by decide) (by decide) 2 L 1 2 hl (by decide) h old

end Reconfigure

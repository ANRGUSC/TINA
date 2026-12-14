import Sea.Capacity

/-!
Pool schedules over any list of worlds. Repeating worlds gives integer mass.
There are n+1 offers in each world, one before each service opportunity.
Only the first n opportunities affect admission. All n+1 affect paid work.
-/
namespace Commitment

open Routing

variable {W : Type}

def total (ws : List W) (f : W → Nat) : Nat := (ws.map f).sum

theorem total_congr (ws : List W) {f g : W → Nat} (h : ∀ w ∈ ws, f w = g w) :
    total ws f = total ws g :=
  congrArg List.sum (List.map_congr_left h)

theorem total_mono (ws : List W) {f g : W → Nat} (h : ∀ w ∈ ws, f w ≤ g w) :
    total ws f ≤ total ws g := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    exact Nat.add_le_add (h w (by simp)) (ih (fun v hv => h v (by simp [hv])))

theorem total_const (ws : List W) (c : Nat) :
    total ws (fun _ => c) = ws.length * c := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    change c + total ws _ = _
    rw [ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem total_add (ws : List W) (f g : W → Nat) :
    total ws (fun w => f w + g w) = total ws f + total ws g := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem total_scale (ws : List W) (c : Nat) (f : W → Nat) :
    total ws (fun w => c * f w) = c * total ws f := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    rw [ih]

theorem failures_le_misses (xs : List Slot) : failures xs ≤ misses xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons s xs ih => cases s <;> simp only [failures, misses] <;> omega

theorem failures_take_le (xs : List Slot) (n : Nat) : failures (xs.take n) ≤ failures xs := by
  have h := failures_append (xs.take n) (xs.drop n)
  rw [List.take_append_drop] at h
  omega

theorem misses_take_le (xs : List Slot) (n : Nat) : misses (xs.take n) ≤ misses xs := by
  have h := misses_append (xs.take n) (xs.drop n)
  rw [List.take_append_drop] at h
  omega

theorem drops_take (xs : List Slot) (k n : Nat) (hx : xs.length = n + 1) :
    drops k xs = misses (xs.take n) - k := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, x, rfl⟩
  · simp at hx
  · rw [List.concat_eq_append] at hx ⊢
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hx
    rw [← hx, List.take_left, drops_last]

/-- A finite-population bound. Concentrating all misses in all-miss worlds
maximizes the loss per miss. Spreading misses can absorb up to k per world. -/
theorem drop_bounds (ws : List W) (r : W → List Slot) (k n : Nat)
    (hr : ∀ w ∈ ws, (r w).length = n + 1) :
    let m := total ws (fun w => misses ((r w).take n))
    let d := total ws (fun w => drops k (r w))
    d ≤ m ∧ m ≤ d + ws.length * k ∧ n * d ≤ (n - k) * m := by
  refine ⟨total_mono ws (fun w hw => ?_), ?_, ?_⟩
  · rw [drops_take _ k n (hr w hw)]
    exact Nat.sub_le _ _
  · dsimp only
    rw [← total_const, ← total_add]
    apply total_mono
    intro w hw
    rw [drops_take _ k n (hr w hw)]
    omega
  · dsimp only
    rw [← total_scale, ← total_scale]
    apply total_mono
    intro w hw
    rw [drops_take _ k n (hr w hw)]
    have hm := misses_le_length ((r w).take n)
    rw [List.length_take] at hm
    have h := Nat.mul_le_mul_left k (show misses ((r w).take n) ≤ n by omega)
    rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm n k]
    omega

theorem pooled_conservation (ws : List W) (r : W → List Slot) (k n : Nat)
    (hr : ∀ w ∈ ws, (r w).length = n + 1) :
    total ws (fun w => delivered k (r w)) + total ws (fun w => drops k (r w)) =
      ws.length * (n + 1) := by
  rw [← total_add, ← total_const]
  exact total_congr ws fun w hw => (conservation k _).trans (hr w hw)

theorem pooled_accounting (ws : List W) (r : W → List Slot) (k : Nat) :
    total ws (fun w => attempts k (r w)) =
      total ws (fun w => delivered k (r w)) + total ws (fun w => failures (r w)) := by
  rw [← total_add]
  exact total_congr ws fun _ _ => accounting _ _

theorem pooled_positive (ws : List W) (r : W → List Slot) (k n : Nat)
    (hr : ∀ w ∈ ws, (r w).length = n + 1) (h : ws ≠ []) :
    0 < total ws (fun w => delivered k (r w)) := by
  cases ws with
  | nil => contradiction
  | cons w ws =>
    exact Nat.add_pos_left (delivery_pos k _ (by rw [hr w (by simp)]; omega)) _

/-- Both ratios pool numerator and denominator over all worlds before division. -/
structure Win (ws : List W) (r l : W → List Slot) (k : Nat) : Prop where
  remote_pos : 0 < total ws (fun w => delivered k (r w))
  local_pos : 0 < total ws (fun w => delivered k (l w))
  drop_lt : total ws (fun w => drops k (l w)) < total ws (fun w => drops k (r w))
  delivery_lt : total ws (fun w => delivered k (r w)) < total ws (fun w => delivered k (l w))
  ratio_lt : total ws (fun w => attempts k (l w)) * total ws (fun w => delivered k (r w)) <
    total ws (fun w => attempts k (r w)) * total ws (fun w => delivered k (l w))

theorem ratio_iff (ws : List W) (r l : W → List Slot) (k : Nat) :
    let yr := total ws (fun w => delivered k (r w))
    let yl := total ws (fun w => delivered k (l w))
    total ws (fun w => attempts k (l w)) * yr < total ws (fun w => attempts k (r w)) * yl ↔
    total ws (fun w => failures (l w)) * yr < total ws (fun w => failures (r w)) * yl := by
  dsimp only
  rw [pooled_accounting, pooled_accounting, Nat.add_mul, Nat.add_mul,
    Nat.mul_comm (total ws (fun w => delivered k (l w))), Nat.add_lt_add_iff_left]

private theorem win_of_bounds (ws : List W) (r l : W → List Slot) (k n : Nat)
    (hr : ∀ w ∈ ws, (r w).length = n + 1)
    (hl : ∀ w ∈ ws, (l w).length = n + 1)
    (hd : total ws (fun w => drops k (l w)) < total ws (fun w => drops k (r w)))
    (hf : total ws (fun w => failures (l w)) ≤ total ws (fun w => failures (r w)))
    (hp : 0 < total ws (fun w => failures (r w))) : Win ws r l k := by
  have hne : ws ≠ [] := by rintro rfl; simp [total] at hp
  have hy : total ws (fun w => delivered k (r w)) < total ws (fun w => delivered k (l w)) := by
    have := pooled_conservation ws r k n hr
    have := pooled_conservation ws l k n hl
    omega
  refine ⟨pooled_positive ws r k n hr hne, pooled_positive ws l k n hl hne, hd, hy, ?_⟩
  exact (ratio_iff ws r l k).mpr <|
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hf) (Nat.mul_lt_mul_of_pos_left hy hp)

/-- Separate certificates for admission and attempts. The first inequality
uses only the two prefix means, and accounts for the local buffer too. -/
theorem sharp_win (ws : List W) (r l : W → List Slot) (k n : Nat)
    (hr : ∀ w ∈ ws, (r w).length = n + 1)
    (hl : ∀ w ∈ ws, (l w).length = n + 1)
    (hd : (n - k) * total ws (fun w => misses ((l w).take n)) + n * (ws.length * k) <
      n * total ws (fun w => misses ((r w).take n)))
    (hf : total ws (fun w => failures (l w)) ≤ total ws (fun w => failures (r w)))
    (hp : 0 < total ws (fun w => failures (r w))) : Win ws r l k := by
  refine win_of_bounds ws r l k n hr hl ?_ hf hp
  have upper := (drop_bounds ws l k n hl).2.2
  have lower := Nat.mul_le_mul_left n (drop_bounds ws r k n hr).2.1
  rw [Nat.mul_add] at lower
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  omega

/-- Simpler sufficient condition. Losing at most k misses per world to the
buffer still leaves a strict gap in losses, independent of the final slot. -/
theorem split_win (ws : List W) (r l : W → List Slot) (k n : Nat)
    (hr : ∀ w ∈ ws, (r w).length = n + 1)
    (hl : ∀ w ∈ ws, (l w).length = n + 1)
    (hd : total ws (fun w => misses ((l w).take n)) + ws.length * k <
      total ws (fun w => misses ((r w).take n)))
    (hf : total ws (fun w => failures (l w)) ≤ total ws (fun w => failures (r w)))
    (hp : 0 < total ws (fun w => failures (r w))) : Win ws r l k := by
  refine win_of_bounds ws r l k n hr hl ?_ hf hp
  have upper := (drop_bounds ws l k n hl).1
  have lower := (drop_bounds ws r k n hr).2.1
  omega

/-- One prefix error floor and one full-horizon local upper bound suffice.
The premise counts actual remote failures. No independence assumption is used. -/
theorem strict_win (ws : List W) (r l : W → List Slot) (k n : Nat)
    (hr : ∀ w ∈ ws, (r w).length = n + 1)
    (hl : ∀ w ∈ ws, (l w).length = n + 1)
    (h : total ws (fun w => misses (l w)) + ws.length * k <
      total ws (fun w => failures ((r w).take n))) : Win ws r l k := by
  have lp := total_mono ws fun w _ => misses_take_le (l w) n
  have lf := total_mono ws fun w _ => failures_le_misses (l w)
  have rp := total_mono ws fun w _ => failures_le_misses ((r w).take n)
  have rf := total_mono ws fun w _ => failures_take_le (r w) n
  apply split_win ws r l k n hr hl <;> omega

end Commitment

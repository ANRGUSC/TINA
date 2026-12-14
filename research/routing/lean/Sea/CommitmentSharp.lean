import Sea.Commitment

/-!
For one bound on each mean prefix miss count, characterize when every
eligible pair of schedules satisfies both strict inequalities. The extremal
laws use finite integer masses. No claim of attainability for a prescribed
joint law or a specific controller's observations follows.
-/
namespace Commitment

open Routing

/-- Uniform guarantee with local prefix mean at most a/m and remote prefix
mean at least b/m. Full-schedule failures are ordered with a positive remote
total. The buffer has k+1 places and there are n+1 offers. -/
def Guarantees (m n k a b : Nat) : Prop :=
  ∀ {W : Type} (ws : List W) (r l : W → List Slot),
    (∀ w ∈ ws, (r w).length = n + 1) →
    (∀ w ∈ ws, (l w).length = n + 1) →
    m * total ws (fun w => misses ((l w).take n)) ≤ ws.length * a →
    ws.length * b ≤ m * total ws (fun w => misses ((r w).take n)) →
    total ws (fun w => failures (l w)) ≤ total ws (fun w => failures (r w)) →
    0 < total ws (fun w => failures (r w)) →
    Win ws r l k

theorem mean_win {m n k a b : Nat} (h : (n - k) * a + n * (m * k) < n * b) :
    Guarantees m n k a b := by
  intro W ws r l hr hl ha hb hf hp
  have hw : 0 < ws.length := List.length_pos_iff.mpr (by rintro rfl; simp [total] at hp)
  apply sharp_win ws r l k n hr hl _ hf hp
  apply Nat.lt_of_mul_lt_mul_left (a := m)
  have lower := Nat.mul_le_mul_left n hb
  have upper := Nat.add_le_add_left (Nat.mul_le_mul_left (n - k) ha) (ws.length * (n * (m * k)))
  have gap := Nat.mul_lt_mul_of_pos_left h hw
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] at lower upper gap ⊢
  omega

private theorem total_append {W : Type} (xs ys : List W) (f : W → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.cons_append, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem first_mass (N t c : Nat) (ht : t ≤ N) :
    total (List.range N) (fun i => if i < t then c else 0) = t * c := by
  induction N with
  | zero => simp [Nat.eq_zero_of_le_zero ht, total]
  | succ N ih =>
    by_cases h : t ≤ N
    · rw [List.range_succ, total_append, ih h]
      simp [total, Nat.not_lt.mpr h]
    · rw [total_congr _ (g := fun _ => c) (by
        intro i hi
        have := List.mem_range.mp hi
        rw [if_pos (by omega)]), total_const, List.length_range, show t = N + 1 by omega]

/-- Interpolate between u and v with integer masses, with c copies of the law. -/
private def mix (m x u v c i : Nat) : Nat :=
  if i < c * (x - m * u) then v else u

private theorem mix_mean {m x u v : Nat} (c : Nat)
    (huv : u ≤ v) (hu : m * u ≤ x) (hv : x ≤ m * v) :
    let ws := List.range (c * (v - u) * m)
    m * total ws (mix m x u v c) = ws.length * x := by
  have ht : c * (x - m * u) ≤ c * (v - u) * m := by
    rw [Nat.mul_assoc, Nat.mul_comm (v - u), Nat.mul_sub m v u]
    apply Nat.mul_le_mul_left
    omega
  have eq : mix m x u v c =
      fun i => u + if i < c * (x - m * u) then v - u else 0 := by
    funext i
    unfold mix
    split <;> omega
  dsimp only
  rw [eq, total_add, total_const, first_mass _ _ _ ht, List.length_range,
      Nat.mul_right_comm c (x - m * u), Nat.mul_assoc (c * (v - u)) m u,
      ← Nat.mul_add, Nat.add_sub_of_le hu]
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- Choose an interpolation interval on which the overflow function is affine. -/
private theorem endpoints (m n k b : Nat) (hn : 0 < n) (hb : b ≤ m * n) :
    ∃ u v : Nat, u < v ∧ v ≤ n ∧ m * u ≤ b ∧ b ≤ m * v ∧ (v ≤ k ∨ k ≤ u) := by
  by_cases hk : n ≤ k
  · exact ⟨0, n, hn, (Nat.le_refl _), by simp, hb, .inl hk⟩
  by_cases hm : m * k ≤ b
  · exact ⟨k, n, by omega, (Nat.le_refl _), hm, hb, .inr (Nat.le_refl _)⟩
  have hk' : k ≠ 0 := by rintro rfl; simp at hm
  exact ⟨0, k, by omega, by omega, by simp, by omega, .inl (Nat.le_refl _)⟩

private def burst (n t : Nat) (last : Slot) : List Slot :=
  (List.replicate t .fail ++ List.replicate (n - t) .hit) ++ [last]

private theorem burst_stats {n t : Nat} (h : t ≤ n) (last : Slot) (hl : last ≠ .idle) :
    let xs := burst n t last
    xs.length = n + 1 ∧ .idle ∉ xs ∧ misses (xs.take n) = t ∧
    failures xs = t + failures [last] := by
  have bad (j : Nat) :
      misses (List.replicate j .fail) = j ∧ failures (List.replicate j .fail) = j := by
    induction j with
    | zero => simp [misses, failures]
    | succ j ih => simp [List.replicate_succ, misses, failures, ih]
  have good (j : Nat) :
      misses (List.replicate j .hit) = 0 ∧ failures (List.replicate j .hit) = 0 := by
    induction j with
    | zero => simp [misses, failures]
    | succ j ih => simp [List.replicate_succ, misses, failures, ih]
  have aux : (List.replicate t Slot.fail ++ List.replicate (n - t) Slot.hit).length = n := by
    simp [Nat.add_sub_of_le h]
  dsimp only [burst]
  rw [List.take_append_of_le_length (Nat.le_of_eq aux.symm), List.take_of_length_le (Nat.le_of_eq aux)]
  simp [aux, misses_append, failures_append, bad, good, List.mem_replicate, Ne.symm hl,
    Nat.add_sub_of_le h]
  omega

/-- Extremal schedules are work conserving. Their last opportunities give
a local hit and a remote failure, ensuring positive remote failures. -/
structure Extreme (ws : List Nat) (r l : Nat → List Slot) (m n k a b : Nat) : Prop where
  positive : 0 < ws.length
  remote : ∀ w ∈ ws, (r w).length = n + 1
  localLength : ∀ w ∈ ws, (l w).length = n + 1
  work : ∀ w ∈ ws, .idle ∉ r w ∧ .idle ∉ l w
  meanL : m * total ws (fun w => misses ((l w).take n)) = ws.length * a
  meanR : m * total ws (fun w => misses ((r w).take n)) = ws.length * b
  upper : n * total ws (fun w => drops k (l w)) =
    (n - k) * total ws (fun w => misses ((l w).take n))
  lower : total ws (fun w => drops k (r w)) =
    total ws (fun w => misses ((r w).take n)) - ws.length * k
  paidL : total ws (fun w => failures (l w)) = total ws (fun w => misses ((l w).take n))
  paidR : total ws (fun w => failures (r w)) =
    total ws (fun w => misses ((r w).take n)) + ws.length

theorem sharp_witness (m n k a b : Nat) (hm : 0 < m) (hn : 0 < n)
    (ha : a ≤ m * n) (hb : b ≤ m * n) :
    ∃ ws r l, Extreme ws r l m n k a b := by
  obtain ⟨u, v, huv, hv, hub, hbv, side⟩ := endpoints m n k b hn hb
  let ws := List.range (n * (v - u) * m)
  let f := mix m a 0 n (v - u)
  let g := mix m b u v n
  let l := fun i => burst n (f i) .hit
  let r := fun i => burst n (g i) .fail
  have lo (i : Nat) : f i = 0 ∨ f i = n := by unfold f mix; split <;> simp
  have hi (i : Nat) : g i = u ∨ g i = v := by unfold g mix; split <;> simp
  have ls (i : Nat) := burst_stats (n := n) (t := f i)
    (by rcases lo i with h | h <;> omega) .hit (by decide)
  have rs (i : Nat) := burst_stats (n := n) (t := g i)
    (by rcases hi i with h | h <;> omega) .fail (by decide)
  have ml : (fun w => misses ((l w).take n)) = f := funext fun i => (ls i).2.2.1
  have mr : (fun w => misses ((r w).take n)) = g := funext fun i => (rs i).2.2.1
  refine ⟨ws, r, l, ?_, fun w _ => (rs w).1, fun w _ => (ls w).1,
    fun w _ => ⟨(rs w).2.1, (ls w).2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ws
    rw [List.length_range]
    exact Nat.mul_pos (Nat.mul_pos hn (by omega)) hm
  · rw [ml]
    unfold ws f
    rw [Nat.mul_comm n (v - u)]
    exact mix_mean (v - u) (Nat.zero_le n) (by simp) ha
  · rw [mr]
    exact mix_mean n (Nat.le_of_lt huv) hub hbv
  · rw [ml, ← total_scale, ← total_scale]
    apply total_congr
    intro w _
    rw [drops_take _ k n (ls w).1, (ls w).2.2.1]
    rcases lo w with h | h <;> rw [h] <;> simp [Nat.mul_comm]
  · rw [mr]
    rcases side with side | side
    · have zero : total ws (fun w => drops k (r w)) = total ws (fun _ => 0) := by
        apply total_congr
        intro w _
        rw [drops_take _ k n (rs w).1, (rs w).2.2.1]
        rcases hi w with h | h <;> omega
      have le : total ws g ≤ total ws (fun _ => k) := by
        apply total_mono
        intro w _
        rcases hi w with h | h <;> omega
      rw [total_const] at le
      rw [zero, total_const, Nat.mul_zero, Nat.sub_eq_zero_of_le le]
    · have eq : total ws (fun w => drops k (r w)) + ws.length * k = total ws g := by
        rw [← total_const, ← total_add]
        apply total_congr
        intro w _
        rw [drops_take _ k n (rs w).1, (rs w).2.2.1]
        rcases hi w with h | h <;> omega
      omega
  · rw [ml]
    exact total_congr ws fun i _ => (ls i).2.2.2
  · rw [mr, ← Nat.mul_one ws.length, ← total_const, ← total_add]
    exact total_congr ws fun i _ => (rs i).2.2.2

/-- Necessary and sufficient for a guarantee from these summaries alone.
The remote lower bound b/m must be feasible. Equality never forces a strict win,
even when both schedules always attempt. -/
theorem sharp_iff (m n k a b : Nat) (hm : 0 < m) (hb : b ≤ m * n) :
    Guarantees m n k a b ↔ (n - k) * a + n * (m * k) < n * b := by
  refine ⟨?_, mean_win⟩
  intro h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    have eq : b = 0 := by simpa using hb
    subst b
    let f := fun _ : Unit => [Slot.fail]
    have hw := h [()] f f (by intros; rfl) (by intros; rfl)
      (by simp [f, total, misses]) (by simp) (Nat.le_refl _) (by simp [f, total, failures])
    exact (Nat.lt_irrefl _ hw.drop_lt).elim
  obtain ⟨ws, r, l, x⟩ := sharp_witness m n k (min a b) b hm hn (by omega) hb
  have paid : 0 < total ws (fun w => failures (r w)) := by
    rw [x.paidR]
    exact Nat.add_pos_right _ x.positive
  by_cases hab : a ≤ b
  · have left := x.meanL
    rw [Nat.min_eq_left hab] at left
    have ordered : total ws (fun w => failures (l w)) ≤ total ws (fun w => failures (r w)) := by
      rw [x.paidR, x.paidL]
      apply Nat.le_trans _ (Nat.le_add_right _ _)
      apply Nat.le_of_mul_le_mul_left _ hm
      rw [left, x.meanR]
      exact Nat.mul_le_mul_left _ hab
    have win := h ws r l x.remote x.localLength (Nat.le_of_eq left)
      (Nat.le_of_eq x.meanR.symm) ordered paid
    have gap := Nat.mul_lt_mul_of_pos_left win.drop_lt hn
    rw [x.upper, x.lower, Nat.mul_sub] at gap
    have strict : (n - k) * total ws (fun w => misses ((l w).take n)) +
        n * (ws.length * k) < n * total ws (fun w => misses ((r w).take n)) := by omega
    have scaled := Nat.mul_lt_mul_of_pos_left strict hm
    rw [Nat.mul_add, Nat.mul_left_comm m (n - k), left,
        Nat.mul_left_comm m n (total ws _), x.meanR] at scaled
    apply Nat.lt_of_mul_lt_mul_left (a := ws.length)
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      at scaled ⊢
    exact scaled
  · have weak := Nat.mul_le_mul_left ws.length (show b ≤ a by omega)
    rw [← x.meanR] at weak
    have win := h ws r r x.remote x.remote weak (Nat.le_of_eq x.meanR.symm)
      (Nat.le_refl _) paid
    exact (Nat.lt_irrefl _ win.drop_lt).elim

end Commitment

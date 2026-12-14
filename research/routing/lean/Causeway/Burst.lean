import Sea.Capacity

/-!
A persistent outage of the initial path. The alternate is up.
Changing paths after d failed transmissions leaves at least one successful
slot in the burst. If the change never occurs the two words are identical.
-/

namespace Routing.Burst

open Slot

def switched (d r : Nat) : List Slot :=
  List.replicate d fail ++ List.replicate (r+1) hit

def stuck (n : Nat) : List Slot := List.replicate n fail

theorem hits (r : Nat) :
    misses (List.replicate r hit) = 0 ∧ failures (List.replicate r hit) = 0 := by
  induction r with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih => simp [List.replicate_succ, misses, failures, ih]

theorem bad (d : Nat) : misses (stuck d) = d ∧ failures (stuck d) = d := by
  unfold stuck
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih => simp [List.replicate_succ, misses, failures, ih]

theorem last_copy (x : Slot) (n : Nat) :
    List.replicate (n+1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ n ih => exact (List.replicate_succ.trans (congrArg (List.cons x) ih)).trans (by rw [List.replicate_succ, List.cons_append])

theorem switched_counts (k d r : Nat) :
    drops k (switched d r) = d - k ∧
    delivered k (switched d r) = d+r+1 - (d-k) ∧
    attempts k (switched d r) = delivered k (switched d r) + d := by
  have hd : drops k (switched d r) = d - k := by
    rw [switched, last_copy, ← List.append_assoc, drops_last, misses_append, (hits _).1]
    exact congrArg (fun v => v-k) (bad d).1
  have hf : failures (switched d r) = d := by
    rw [switched, failures_append, (hits _).2]
    exact (bad d).2
  have hc := conservation k (switched d r)
  have hl : (switched d r).length = d + (r+1) := by simp [switched]
  rw [hl, hd] at hc
  exact ⟨hd, by omega, by rw [accounting, hf]⟩

theorem stuck_counts (k n : Nat) :
    drops k (stuck (n+1)) = n-k ∧
    delivered k (stuck (n+1)) = min (n+1) (k+1) ∧
    attempts k (stuck (n+1)) = delivered k (stuck (n+1)) + (n+1) := by
  have hd : drops k (stuck (n+1)) = n-k := by
    rw [stuck, last_copy, drops_last]
    exact congrArg (fun v => v-k) (bad n).1
  have hc := conservation k (stuck (n+1))
  have hl : (stuck (n+1)).length = n+1 := List.length_replicate ..
  rw [hl, hd] at hc
  exact ⟨hd, by omega, by rw [accounting, (bad _).2]⟩

/-- Attempt ratios are compared without division or rounding. -/
def cheaper (k : Nat) (x y : List Slot) : Prop :=
  attempts k x * delivered k y < attempts k y * delivered k x

theorem ratio_of_counts {k : Nat} {x y : List Slot}
    (h : 0 < delivered k y) (hy : delivered k y ≤ delivered k x)
    (hf : failures x < failures y) : cheaper k x y := by
  unfold cheaper
  rw [accounting, accounting, Nat.add_mul, Nat.add_mul, Nat.mul_comm (delivered k y)]
  exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right hf h) (Nat.mul_le_mul_left _ hy)) _

/-- L = d+r+1, physical K = k+1. Strict loss improvement requires that
the stale route overflow AND at least one more arrival after the first hit. -/
theorem exact_threshold (k d r : Nat) :
    let x := switched d r
    let y := stuck (d+r+1)
    0 < delivered k y ∧ delivered k y ≤ delivered k x ∧ cheaper k x y ∧
    (drops k x < drops k y ↔ k+1 < d+r+1 ∧ d+1 < d+r+1) := by
  obtain ⟨hd, hy, ht⟩ := switched_counts k d r
  obtain ⟨hd', hy', ht'⟩ := stuck_counts k (d+r)
  have hf := accounting k (switched d r)
  have hf' := accounting k (stuck (d+r+1))
  refine ⟨by omega, by omega, ratio_of_counts (by omega) (by omega) (by omega), by omega⟩

end Routing.Burst

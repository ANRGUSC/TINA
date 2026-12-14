import Sea.Pressure

/-!
The path has L queues of capacity 2L, a unit gap at every edge, and a
unit gap on the exit at L-1. The two extremal profiles differ by L at
*every* queue. Their mass difference is exactly the warm burst size.
-/

namespace Pressure.Line

variable {L : Nat}

def net (L : Nat) : Net (Fin L) where
  nodes := List.finRange L
  distinct := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    rw [List.getElem_finRange, List.getElem_finRange] at eq
    have : i = j := congrArg Fin.val eq
    omega
  complete := by
    intro i
    apply List.mem_iff_getElem.mpr
    refine ⟨i.val, by simp, ?_⟩
    rw [List.getElem_finRange]
    rfl
  cap := fun _ => 2 * L
  edge := fun u v h => u.val + 1 = v.val ∧ h = 1
  positive := by
    intro _ _ h e
    exact e.2 ▸ Nat.zero_lt_one
  outlet := fun u h => u.val + 1 = L ∧ h = 1

def source (hL : 2 ≤ L) : Fin L := ⟨0, by omega⟩

def last (hL : 2 ≤ L) : Fin L := ⟨L-1, by omega⟩

def E (L : Nat) : Q (Fin L) := fun i => 2 * L - i.val

def B (L : Nat) : Q (Fin L) := fun i => L - i.val

theorem E_valid (L : Nat) : Below (E L) (net L).cap :=
  fun _ => Nat.sub_le ..

theorem B_le_E (L : Nat) : Below (B L) (E L) := by
  intro i
  unfold B E
  omega

theorem B_valid (L : Nat) : Below (B L) (net L).cap :=
  fun i => Nat.le_trans (B_le_E L i) (E_valid L i)

theorem E_full (hL : 2 ≤ L) : E L (source hL) = (net L).cap (source hL) := rfl

theorem B_last (hL : 2 ≤ L) : B L (last hL) = 1 := by
  simp only [B, last]
  omega

theorem E_stable (L : Nat) : Stable (net L) false (E L) := by
  intro _ step
  cases step with
  | hop e _ g =>
    obtain ⟨adj, gap⟩ := e
    unfold E at g
    omega
  | out no _ _ => contradiction

theorem B_stable (L : Nat) : Stable (net L) true (B L) := by
  intro _ step
  cases step with
  | hop e _ g =>
    obtain ⟨adj, gap⟩ := e
    unfold B at g
    omega
  | out _ e g =>
    obtain ⟨endpt, gap⟩ := e
    unfold B at g
    omega

/-- A full receiver also satisfies the slope bound, by equal capacities. -/
theorem slope {q : Q (Fin L)} {live : Bool} (valid : Below q (net L).cap)
    (stable : Stable (net L) live q) {i j : Fin L} (adj : i.val + 1 = j.val) :
    q i ≤ q j + 1 := by
  apply Nat.le_of_not_gt
  intro gate
  have bound : q i ≤ 2 * L := valid i
  have space : q j < 2 * L := by omega
  exact stable _ (.hop (u := i) (v := j) (h := 1) ⟨adj, rfl⟩ space gate)

theorem E_least (hL : 2 ≤ L) {q : Q (Fin L)} (valid : Below q (net L).cap)
    (stable : Stable (net L) false q)
    (full : q (source hL) = (net L).cap (source hL)) :
    Below (E L) q := by
  cases L with
  | zero => omega
  | succ n =>
    intro i
    induction i using Fin.induction with
    | zero => exact Nat.le_of_eq full.symm
    | succ j ih =>
      have step := slope valid stable (i := j.castSucc) (j := j.succ) rfl
      simp only [E, Fin.val_succ, Fin.coe_castSucc] at ih ⊢
      omega

theorem B_greatest {q : Q (Fin L)} (valid : Below q (net L).cap)
    (stable : Stable (net L) true q) : Below q (B L) := by
  cases L with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      have e : (net (n+1)).outlet (Fin.last n) 1 := ⟨rfl, rfl⟩
      have bound : q (Fin.last n) ≤ 1 :=
        Nat.le_of_not_gt fun g => stable _ (.out rfl e g)
      simp only [B, Fin.val_last]
      omega
    | cast j ih =>
      have step := slope valid stable (i := j.castSucc) (j := j.succ) rfl
      simp only [B, Fin.val_succ, Fin.coe_castSucc] at ih ⊢
      omega

theorem gap_at (i : Fin L) : E L i = B L i + L := by
  unfold E B
  omega

private theorem sum_gap (is : List (Fin L)) :
    (is.map (E L)).sum = (is.map (B L)).sum + is.length * L := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih, gap_at]
    omega

theorem mass_gap (L : Nat) : mass (net L) (E L) = mass (net L) (B L) + L * L := by
  simpa only [List.length_finRange] using sum_gap (List.finRange L)

end Pressure.Line

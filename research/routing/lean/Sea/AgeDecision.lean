import Std

/-!
# Loss from using one action across a set of possible completions

Masses, utilities and gaps can be cleared to natural numbers on a
finite experiment. The attainable envelope is specified separately.
-/
namespace Routing.AgeDecision

variable {W A I : Type}

structure Experiment (W A : Type) where
  reward : A → W → Nat
  best : W → Nat
  bound : ∀ a w, reward a w ≤ best w
  attain : ∀ w, ∃ a, reward a w = best w

variable (D : Experiment W A)

def total (v : W → Nat) (μ : W → Nat) (xs : List W) :=
  (xs.map (fun w => μ w * v w)).sum

def gap (a : A) (w : W) := D.best w - D.reward a w

theorem split (μ : W → Nat) (xs : List W) (a : A) :
    total D.best μ xs = total (D.reward a) μ xs + total (gap D a) μ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq : μ x * D.best x = μ x * D.reward a x + μ x * gap D a x := by
      rw [← Nat.left_distrib, gap, Nat.add_sub_of_le (D.bound a x)]
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem zero_iff (μ : W → Nat) (xs : List W) (a : A) :
    total (gap D a) μ xs = 0 ↔
      ∀ w ∈ xs, 0 < μ w → D.reward a w = D.best w := by
  induction xs with
  | nil => simp [total]
  | cons w xs ih =>
    have eq : total (gap D a) μ (w::xs) =
        μ w * gap D a w + total (gap D a) μ xs := rfl
    rw [eq, Nat.add_eq_zero_iff, ih]
    have hw := D.bound a w
    simp only [gap, Nat.mul_eq_zero, List.forall_mem_cons]
    exact and_congr (by omega) Iff.rfl

/-- The decision may depend on the signal, including all dated history.
An action attaining the upper bound must attain it throughout its support. -/
theorem common (μ : W → Nat) (xs : List W) :
    (∃ a, total D.best μ xs = total (D.reward a) μ xs) ↔
    ∃ a, ∀ w ∈ xs, 0 < μ w → D.reward a w = D.best w := by
  apply exists_congr
  intro a
  rw [split D μ xs a, ← zero_iff]
  omega

theorem obstruction (μ : W → Nat) (xs : List W) (a : A) {w : W}
    (inside : w ∈ xs) (miss : D.reward a w < D.best w) :
    total (D.reward a) μ xs + μ w ≤ total D.best μ xs := by
  rw [split D μ xs a]
  apply Nat.add_le_add_left
  have h : μ w ≤ μ w * gap D a w :=
    Nat.le_mul_of_pos_right _ (by unfold gap; omega)
  refine Nat.le_trans h ?_
  induction xs with
  | nil => simp at inside
  | cons x xs ih =>
    have eq : total (gap D a) μ (x::xs) =
        μ x * gap D a x + total (gap D a) μ xs := rfl
    rw [eq]
    rcases List.mem_cons.mp inside with e|t
    · subst x; omega
    · have := ih t
      omega

def Fails (states : W → Prop) : Prop :=
  ¬∃ a, ∀ w, states w → D.reward a w = D.best w

def Varies (read : W → I → Bool) (states : W → Prop) (i : I) :=
  ∃ x y, states x ∧ states y ∧ read x i ≠ read y i

def cell (read : W → I → Bool) (current : I → Prop) (x y : W) :=
  ∀ i, current i → read y i = read x i

/-- Full recovery iff the current coordinates hit every obstruction.
No rank or product hypothesis is needed here. -/
theorem hit (read : W → I → Bool) (current : I → Prop) (inh : Nonempty A) :
    (∀ x, ∃ a, ∀ y, cell read current x y → D.reward a y = D.best y) ↔
    (∀ S, Fails D S → ∃ i, current i ∧ Varies read S i) := by
  classical
  constructor
  · intro ok S bad
    apply Classical.byContradiction
    intro no
    have some : ∃ x, S x := by
      have by_contra_empty : (¬∃ x, S x) → False := by
        intro none
        exact bad ⟨Classical.choice inh, fun w hw => False.elim (none ⟨w,hw⟩)⟩
      exact Classical.byContradiction by_contra_empty
    obtain ⟨x, hx⟩ := some
    obtain ⟨a, ha⟩ := ok x
    apply bad
    refine ⟨a, fun w hw => ha w ?_⟩
    intro i ci
    exact Classical.byContradiction fun ne => no ⟨i,ci,w,x,hw,hx,ne⟩
  · intro ok x
    apply Classical.byContradiction
    intro bad
    obtain ⟨i,ci,w,v,hw,hv,ne⟩ := ok (cell read current x) bad
    exact ne ((hw i ci).trans (hv i ci).symm)

theorem sandwich {y h l r m g : Nat}
    (current : l ≤ h) (upper : h ≤ y)
    (charge : m*h + r*y ≤ m*y + r*l) (gain : g = y - h) :
    r*(y-l) ≤ m*g ∧ g ≤ y-l := by
  subst g
  rw [Nat.mul_sub, Nat.mul_sub]
  omega

end Routing.AgeDecision

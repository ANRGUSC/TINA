import Std

/-!
# Which delayed relays can cause a strict rate loss?

A circuit is a minimal set of labels that cannot all be served at once.
Only heredity and existence of a minimal obstruction are needed below.
Finiteness supplies the latter for every finite family of matchable sets.
-/
namespace Routing.MultiMixed

variable {ι : Type}

def Circuit (ok : (ι → Prop) → Prop) (C : ι → Prop) : Prop :=
  ¬ok C ∧ ∀ i, C i → ok (fun x => C x ∧ x ≠ i)

structure Family (ι : Type) where
  ok : (ι → Prop) → Prop
  shrink : ∀ {A B}, ok A → (∀ x, B x → A x) → ok B
  obstruction : ∀ A, ¬ok A → ∃ C, Circuit ok C ∧ ∀ x, C x → A x

variable (f : Family ι) (U : ι → Prop)

/-- The known basis and every unknown that fits individually beside it. -/
def pool (B : ι → Prop) : ι → Prop :=
  fun i => B i ∨ (U i ∧ f.ok (fun j => B j ∨ j = i))

def safe : Prop :=
  ∀ C, Circuit f.ok C → ∀ i j, C i → C j → U i → U j → i = j

theorem combine (h : safe f U) {B : ι → Prop} (hb : f.ok B) :
    f.ok (pool f U B) := by
  classical
  apply Classical.byContradiction
  intro bad
  obtain ⟨C, hc, sub⟩ := f.obstruction _ bad
  apply hc.1
  by_cases all : ∀ i, C i → B i
  · exact f.shrink hb all
  have miss : ∃ i, C i ∧ ¬ B i := by
    apply Classical.byContradiction
    intro no
    exact all fun i hi => Classical.byContradiction fun n => no ⟨i, hi, n⟩
  obtain ⟨i, hi, ni⟩ := miss
  obtain ⟨ui, one⟩ := (sub i hi).resolve_left ni
  apply f.shrink one
  intro j hj
  rcases sub j hj with bj | ⟨uj, _⟩
  · exact Or.inl bj
  · exact Or.inr (h C hc j i hj hi uj ui)

/-- This characterization has no matroid exchange hypothesis. -/
theorem criterion : safe f U ↔
    ∀ B, f.ok B → (∀ i, B i → ¬U i) → f.ok (pool f U B) := by
  constructor
  · exact fun h _ hb _ => combine f U h hb
  intro feasible C hc i j hi hj ui uj
  apply Classical.byContradiction
  intro ne
  let B := fun x => C x ∧ ¬U x
  have base : f.ok B :=
    f.shrink (hc.2 i hi) (fun x hx => ⟨hx.1, fun eq => hx.2 (eq ▸ ui)⟩)
  apply hc.1
  apply f.shrink (feasible B base (fun _ hx => hx.2))
  intro x hx
  by_cases ux : U x
  · right
    refine ⟨ux, ?_⟩
    have other : ∃ t, C t ∧ U t ∧ x ≠ t := by
      by_cases eq : x = i
      · exact ⟨j, hj, uj, eq.symm ▸ ne⟩
      · exact ⟨i, hi, ui, eq⟩
    obtain ⟨t, ht, ut, diff⟩ := other
    apply f.shrink (hc.2 t ht)
    rintro y (by' | rfl)
    · exact ⟨by'.1, fun eq => by'.2 (eq ▸ ut)⟩
    · exact ⟨hx, diff⟩
  · exact Or.inl ⟨hx, ux⟩

/-- For any precommitted matching there is a feasible live mask C minus
one hidden bit, with all visible bits fixed as in C, missing a delivery. -/
theorem witness {C : ι → Prop} (hc : Circuit f.ok C) {i j : ι}
    (hi : C i) (hj : C j) (ui : U i) (uj : U j) (ne : i ≠ j)
    {A : ι → Prop} (ha : f.ok A) :
    ∃ t, C t ∧ U t ∧ f.ok (fun x => C x ∧ x ≠ t) ∧
      (∀ x, ¬U x → ((C x ∧ x ≠ t) ↔ C x)) ∧
      ∃ x, (C x ∧ x ≠ t) ∧ ¬A x := by
  classical
  have miss : ∃ x, C x ∧ ¬A x := by
    apply Classical.byContradiction
    intro no
    exact hc.1 (f.shrink ha fun x hx => Classical.byContradiction fun n => no ⟨x, hx, n⟩)
  obtain ⟨x, hx, nx⟩ := miss
  have other : ∃ t, C t ∧ U t ∧ x ≠ t := by
    by_cases eq : x = i
    · exact ⟨j, hj, uj, eq.symm ▸ ne⟩
    · exact ⟨i, hi, ui, eq⟩
  obtain ⟨t, ht, ut, diff⟩ := other
  refine ⟨t, ht, ut, hc.2 t ht, ?_, x, ⟨hx, diff⟩, nx⟩
  intro z nz
  exact ⟨And.left, fun hz => ⟨hz, fun eq => nz (eq ▸ ut)⟩⟩

/-- On the fair family, all variables are rates on a common scale.
I bounds informed live matching rank, H the held rate and J rejections.
The last three inequalities compare against 5M/8 at price 17/5. -/
theorem fair {I M H J T : Nat} (pos : 0 < M)
    (info : 128*I ≤ 23*M) (rate : 2*H ≤ M+I)
    (floor : 3*M ≤ 8*H) (reject : H ≤ J+I) (ledger : 3*H+J ≤ T) :
    256*H ≤ 151*M ∧ 8*H < 5*M ∧ 169*H ≤ 48*T ∧ 17*H < 5*T := by
  omega

/-- The fixed order of reports refines every possible division into
known live (0), unknown (1), and known dead (2). -/
def phase (a t : Nat) (v : Bool) : Nat :=
  if a ≤ t then if v then 0 else 2 else 1

theorem order {a b t : Nat} {v w : Bool}
    (before : (v = true ∧ w = false) ∨ (v = true ∧ w = true ∧ a ≤ b) ∨
               (v = false ∧ w = false ∧ b ≤ a)) :
    phase a t v ≤ phase b t w := by
  cases v <;> cases w <;> simp [phase] at before ⊢ <;> split <;> split <;> omega

/-- The two prefix ranks certify simultaneous optimality conditional on
a change date. S and D are live and dead weights on a fresh draw. -/
theorem optimal {l u L V S D : Nat} (live : l ≤ L) (possible : l+u ≤ L+V) :
    (S+D)*l + S*u ≤ (S+D)*L + S*V := by
  have h := Nat.mul_le_mul_left S possible
  have k := Nat.mul_le_mul_left D live
  simp only [Nat.add_mul, Nat.mul_add] at h ⊢
  omega

/-- Gain when one more label is observed, including known failures.
A is the rank of the live prefix, B the rank after adding all later
labels. x and y are the two marginal ranks of the label under study. -/
theorem reveal (S D A B x y : Nat) (dec : y ≤ x) :
    D*(D*A+S*B)+S*(D*(A+x)+S*(B+y)) =
    (S+D)*(D*A+S*(B+y))+S*D*(x-y) := by
  have expand : S*D*x = S*D*(x-y)+S*D*y := by
    rw [← Nat.mul_add, Nat.sub_add_cancel dec]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at expand ⊢
  omega

/-- Diminishing gain between nested reporting sets, for a fixed mask. -/
theorem diminishing {x y z w : Nat} (first : z ≤ x) (second : y ≤ w) :
    z-w ≤ x-y := by omega

end Routing.MultiMixed

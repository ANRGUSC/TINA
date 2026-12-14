import Sea.Pressure

/-! A legal move stays on the same side of every equilibrium that
bounded its starting point. This does not assert that a fixed
scheduler gives a monotone function of the initial occupancies. -/
namespace Pressure

variable {V : Type} {G : Net V} {q r y z : Q V} {live : Bool} {n : Nat}

def bot : Q V := fun _ => 0
def join (x y : Q V) : Q V := fun i => max (x i) (y i)
def meet (x y : Q V) : Q V := fun i => min (x i) (y i)

theorem Below.refl (x : Q V) : Below x x := fun _ => Nat.le_refl _
theorem Below.trans (h : Below q r) (k : Below r y) : Below q y :=
  fun i => Nat.le_trans (h i) (k i)
theorem Below.antisymm (h : Below q r) (k : Below r q) : q = r :=
  funext fun i => Nat.le_antisymm (h i) (k i)
theorem bot_le (x : Q V) : Below bot x := fun i => Nat.zero_le (x i)
theorem join_of_le (h : Below q r) : join q r = r :=
  funext fun i => Nat.max_eq_right (h i)
theorem meet_of_ge (h : Below r q) : meet q r = r :=
  funext fun i => Nat.min_eq_right (h i)
theorem meet_le (q r : Q V) : Below (meet q r) q := fun _ => Nat.min_le_left _ _
theorem le_join (q r : Q V) : Below q (join q r) := fun _ => Nat.le_max_left _ _

variable [DecidableEq V]

theorem stable_iff : Stable G live q ↔
    (∀ u v h, G.edge u v h → q v < G.cap v → q u ≤ q v + h) ∧
    (live = true → ∀ u h, G.outlet u h → q u ≤ h) := by
  constructor
  · intro st
    exact ⟨fun _ _ _ e room => Nat.le_of_not_lt fun gate => st _ (.hop e room gate),
      fun on _ _ e => Nat.le_of_not_lt fun gate => st _ (.out on e gate)⟩
  · rintro ⟨he, ho⟩ _ step
    cases step with
    | hop e space gate => exact Nat.not_le_of_lt gate (he _ _ _ e space)
    | out on port gate => exact Nat.not_le_of_lt gate (ho on _ _ port)

theorem stable_cap (G : Net V) : Stable G false G.cap := by
  apply stable_iff.mpr
  exact ⟨fun _ _ _ _ h => (Nat.lt_irrefl _ h).elim, by simp⟩

theorem stable_bot (G : Net V) (live : Bool) : Stable G live bot := by
  simp [stable_iff, bot]

theorem Stable.internal (s : Stable G live q) : Stable G false q :=
  stable_iff.mpr ⟨(stable_iff.mp s).1, by simp⟩

theorem Stable.joined (a : Stable G live q) (b : Stable G live r) :
    Stable G live (join q r) := by
  obtain ⟨ae, ao⟩ := stable_iff.mp a
  obtain ⟨be, bo⟩ := stable_iff.mp b
  apply stable_iff.mpr
  constructor
  · intro u v h e room
    simp only [join] at room ⊢
    have := ae u v h e (by omega)
    have := be u v h e (by omega)
    omega
  · intro on u h p
    have := ao on u h p
    have := bo on u h p
    simp only [join]
    omega

/-- The left state need only be stable with the exits shut. -/
theorem Stable.met (a : Stable G false q) (b : Stable G live r) :
    Stable G live (meet q r) := by
  apply stable_iff.mpr
  constructor
  · intro u v h e room
    simp only [meet] at room ⊢
    by_cases hv : q v ≤ r v
    · have := (stable_iff.mp a).1 u v h e (by omega)
      omega
    · have := (stable_iff.mp b).1 u v h e (by omega)
      omega
  · intro on u h p
    exact Nat.le_trans (Nat.min_le_right _ _) ((stable_iff.mp b).2 on u h p)

/-- Exits may be active even if the upper barrier is internal only. -/
theorem Step.upper (step : Step G live q r) (st : Stable G false y)
    (bound : Below q y) : Below r y := by
  intro i
  have hi := bound i
  cases step with
  | @hop u v h e space gate =>
    by_cases iv : i = v
    · subst i
      have strict : q v < y v := by
        by_cases eq : y v = q v
        · have up := (stable_iff.mp st).1 _ _ _ e (by omega)
          have := bound u
          omega
        · omega
      have vu : v ≠ u := by intro e; subst v; omega
      simpa [inc, dec, vu] using strict
    · simp only [inc, if_neg iv, dec]
      split <;> omega
  | out =>
    simp only [dec]
    split <;> omega

theorem Step.lower (step : Step G live q r) (st : Stable G live y)
    (bound : Below y q) : Below y r := by
  intro i
  have hi := bound i
  cases step with
  | @hop u v h e space gate =>
    have small := bound v
    have up := (stable_iff.mp st).1 u v h e (by omega)
    simp only [inc, dec]
    split <;> split <;> first | omega | (subst i; omega)
  | @out u h on port gate =>
    have up := (stable_iff.mp st).2 on u h port
    simp only [dec]
    split
    · subst i; omega
    · omega

theorem Run.upper (run : Run G live q r n) (st : Stable G false y)
    (bound : Below q y) : Below r y := by
  induction run with
  | refl => exact bound
  | more step _ ih => exact ih (step.upper st bound)

theorem Run.lower (run : Run G live q r n) (st : Stable G live y)
    (bound : Below y q) : Below y r := by
  induction run with
  | refl => exact bound
  | more step _ ih => exact ih (step.lower st bound)

end Pressure

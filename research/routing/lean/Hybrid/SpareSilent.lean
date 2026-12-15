import Std

/-!
# First test dates with an unobserved redraw

The state can contain the whole history and a fixed private tape. An
action determines the set of exit tests before any of their results
arrive. The observation update can use the action and the tested live
set. The redraw indicator is absent from both functions.

In the arithmetic below all frequencies use a common integer scale.
P and Q are copy and redraw weights. U/V is the probability of one
prescribed outcome on the first m distinct tests.
-/

namespace Routing.SpareSilent

structure Rule (S I : Type) where
  test : S → I → Bool
  observe : S → (I → Bool) → S

namespace Rule

variable {S I : Type} (R : Rule S I) (s : S) (x : I → Bool)

/-- State before slot t on constant live mask x. -/
def run : Nat → S
  | 0 => s
  | t+1 =>
    let h := run t
    R.observe h fun i => R.test h i && x i

/-- Agreement on the tested labels in the first n slots preserves
the state entering slot n, including the choice made in that slot. -/
theorem shadow (y : I → Bool) (n : Nat)
    (agree : ∀ t, t < n → ∀ i, R.test (R.run s x t) i = true → x i = y i) :
    R.run s x n = R.run s y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs := ih fun t ht => agree t (by omega)
    simp only [run, ← hs]
    apply congrArg (R.observe _)
    funext i
    cases hi : R.test (R.run s x n) i with
    | false => rfl
    | true => rw [agree n (by omega) i hi]

/-- Everyone is tested by the end of b slots. The map f records
the first slot of each label. Ties use any fixed label order. -/
def Dates (b : Nat) (f : I → Nat) : Prop :=
  ∀ i, f i < b ∧ R.test (R.run s x (f i)) i = true ∧
    ∀ t, t < f i → R.test (R.run s x t) i = false

/-- Changing only the last label's bit preserves the whole ordered
first-test schedule, including simultaneous tests in the last batch. -/
theorem coupled {b : Nat} {f : I → Nat} (dates : R.Dates s x b f)
    (j : I) (last : ∀ i, f i ≤ f j)
    (y : I → Bool) (agree : ∀ i, i ≠ j → x i = y i) : R.Dates s y b f := by
  have same (n : Nat) (hn : n ≤ f j) : R.run s x n = R.run s y n := by
    apply R.shadow
    intro t ht i used
    apply agree
    intro e
    subst i
    rw [(dates j).2.2 t (by omega)] at used
    contradiction
  intro i
  refine ⟨(dates i).1, ?_, ?_⟩
  · rw [← same _ (last i)]
    exact (dates i).2.1
  · intro t ht
    rw [← same _ (Nat.le_trans (Nat.le_of_lt ht) (last i))]
    exact (dates i).2.2 t ht

private theorem earliest (p : Nat → Bool) (b : Nat)
    (someTest : ∃ t, t < b ∧ p t = true) :
    ∃ n, n < b ∧ p n = true ∧ ∀ t, t < n → p t = false := by
  induction b with
  | zero => obtain ⟨_, h, _⟩ := someTest; omega
  | succ b ih =>
    by_cases h : ∃ t, t < b ∧ p t = true
    · obtain ⟨n, hn, hit, before⟩ := ih h
      exact ⟨n, by omega, hit, before⟩
    · have no (t : Nat) (ht : t < b) : p t = false :=
        Bool.eq_false_iff.mpr fun e => h ⟨t, ht, e⟩
      obtain ⟨t, ht, hit⟩ := someTest
      have e : t = b := by
        have : ¬ t < b := fun h' => h ⟨t, h', hit⟩
        omega
      exact ⟨b, by omega, e ▸ hit, no⟩

/-- Starting with every label marked, the failed labels retry in
the opener. If the opener misses a label, either a live label is
omitted in every slot or the same m bits force the final test. -/
theorem dichotomy {b : Nat} (slots : 0 < b) (pick : (I → Nat) → I)
    (latest : ∀ (f : I → Nat) i, f i ≤ f (pick f))
    (retry : ∀ i, x i = false → R.test s i = true)
    (short : ∃ i, R.test s i = false) :
    (∃ i, x i = true ∧ ∀ t, t < b → R.test (R.run s x t) i = false) ∨
    (∃ f, R.Dates s x b f ∧ x (pick f) = true ∧
      ∀ y, (∀ i, i ≠ pick f → x i = y i) → R.Dates s y b f) := by
  classical
  by_cases full : ∀ i, ∃ t, t < b ∧ R.test (R.run s x t) i = true
  · right
    have first (i : I) := earliest (fun t => R.test (R.run s x t) i) b (full i)
    obtain ⟨f, dates⟩ := Classical.skolem.mp first
    have h : R.Dates s x b f := dates
    refine ⟨f, h, ?_, R.coupled s x h (pick f) (latest f)⟩
    obtain ⟨i, skip⟩ := short
    have pos : 0 < f i := by
      have hit := (h i).2.1
      cases hi : f i with
      | zero => rw [hi, run, skip] at hit; contradiction
      | succ n => omega
    have later := (h (pick f)).2.2 0 (Nat.lt_of_lt_of_le pos (latest f i))
    rw [run] at later
    cases hx : x (pick f) with
    | true => rfl
    | false => rw [retry _ hx] at later; contradiction
  · left
    obtain ⟨i, hi⟩ := Classical.not_forall.mp full
    have miss (t : Nat) (ht : t < b) : R.test (R.run s x t) i = false :=
      Bool.eq_false_iff.mpr fun e => hi ⟨t, ht, e⟩
    refine ⟨i, ?_, miss⟩
    have skip := miss 0 slots
    rw [run] at skip
    cases e : x i with
    | true => rfl
    | false => rw [retry _ e] at skip; contradiction

end Rule

/-- The all-tested opening mass w contains both the all-failed mass d
and a portion u of the mass l with i failures. Among the latter state
c is silent for the entire copy epoch. A record persists on copies.
The fresh bound counts all openers plus forced later completions. -/
theorem drift {P Q U V C d l x w u c a fresh next : Nat}
    (one : 0 < C) (weight : x = C*d + l) (openers : d+u ≤ w)
    (forced : U*(C*w+l) ≤ V*fresh + U*(u+c))
    (carry : P*a + Q*fresh ≤ (P+Q)*next) :
    P*V*a + Q*U*x ≤ (P+Q)*V*next + Q*U*c := by
  have mass : x + u ≤ C*w+l := by
    have h := Nat.mul_le_mul_left C openers
    rw [Nat.mul_add] at h
    have : u ≤ C*u := Nat.le_mul_of_pos_left _ one
    omega
  have fr : U*x ≤ V*fresh + U*c := by
    have h := Nat.mul_le_mul_left U mass
    rw [Nat.mul_add U x] at h
    rw [Nat.mul_add U u] at forced
    omega
  have h := Nat.mul_le_mul_left Q fr
  have k := Nat.mul_le_mul_left V carry
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at h k ⊢
  omega

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

/-- Sum the record drift for E epochs. a and x are indexed by
the number of completed epochs. -/
theorem telescope {P Q U V E : Nat} {a x c : Nat → Nat}
    (step : ∀ j, j < E → P*V*a j + Q*U*x j ≤ (P+Q)*V*a (j+1) + Q*U*c j) :
    (P+Q)*V*a 0 + Q*U*total x E ≤
      (P+Q)*V*a E + Q*V*total a E + Q*U*total c E := by
  induction E with
  | zero => simp [total]
  | succ n ih =>
    have h := ih fun j hj => step j (by omega)
    have k := step n (by omega)
    simp only [total, Nat.add_mul, Nat.mul_add] at h k ⊢
    omega

private theorem sum_le {E u v : Nat} {f g : Nat → Nat}
    (localBound : ∀ i, i < E → u*f i ≤ v*g i) :
    u*total f E ≤ v*total g E := by
  induction E with
  | zero => simp [total]
  | succ n ih =>
    have h := ih fun j hj => localBound j (by omega)
    have k := localBound n (by omega)
    simp only [total, Nat.mul_add]
    omega

/-- Within each epoch the relevant marked states persist from their
first occurrence until the end. This costs just one boundary term. -/
theorem stagger {E : Nat} {x y : Nat → Nat}
    (within : ∀ i, i < E → y i ≤ x (i+1)) :
    total y E + x 0 ≤ total x E + x E := by
  induction E with
  | zero => simp [total]
  | succ n ih =>
    have h := ih fun j hj => within j (by omega)
    have k := within n (by omega)
    simp only [total]
    omega

/-- k = b-1, y and v are slot averages of the weighted state and
the record within each epoch. e counts post-opener excess omissions
per epoch. The last two terms are the exact endpoint allowances. -/
theorem finite {P Q U V k E : Nat} {a x c y v e : Nat → Nat}
    (step : ∀ j, j < E → P*V*a j + Q*U*x j ≤ (P+Q)*V*a (j+1) + Q*U*c j)
    (silent : ∀ j, j < E → k*P*c j ≤ (P+Q)*e j)
    (copy : ∀ j, j < E → P*a j ≤ (P+Q)*v j)
    (within : ∀ j, j < E → y j ≤ x (j+1)) :
    P*Q*k*U*total y E ≤ (P+Q)*Q*k*V*total v E + (P+Q)*Q*U*total e E +
      P*(P+Q)*k*V*a E + P*Q*k*U*x E := by
  have h := Nat.mul_le_mul_left (P*k) (telescope step)
  have s := Nat.mul_le_mul_left (Q*U) (sum_le silent)
  have r := Nat.mul_le_mul_left (Q*k*V) (sum_le copy)
  have w := Nat.mul_le_mul_left (P*Q*k*U) (stagger within)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at h s r w ⊢
  omega

end Routing.SpareSilent

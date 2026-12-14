import Sea.Energy

/-! A grading records how many successful moves each queued item has left. -/

namespace Pressure

variable {V : Type}

def Graded (G : Net V) (d : Q V) : Prop :=
  (∀ {u v h}, G.edge u v h → d u = d v + 1) ∧
  (∀ {u h}, G.outlet u h → d u = 1)

def debt (G : Net V) (d q : Q V) : Nat := mass G (fun i => d i * q i)

variable [DecidableEq V] {G : Net V} {d q r : Q V} {live : Bool} {s : V} {a k j : Nat}

theorem debt_inc (G : Net V) (d q : Q V) (s : V) :
    debt G d (inc q s) = debt G d q + d s := by
  have balance := mass_change (q := fun i => d i * inc q s i)
    (r := fun i => d i * q i) G s (fun i hi => by simp [inc, hi])
  change debt G d (inc q s) + d s * q s = debt G d q + d s * inc q s s at balance
  rw [show inc q s s = q s + 1 by simp [inc], Nat.mul_succ] at balance
  omega

theorem debt_dec (G : Net V) (d : Q V) (hs : 0 < q s) :
    debt G d (dec q s) + d s = debt G d q := by
  have same : inc (dec q s) s = q := by
    funext i
    by_cases e : i = s
    · subst i
      simp [inc, dec, Nat.sub_add_cancel hs]
    · simp [inc, dec, e]
  rw [← debt_inc, same]

theorem step_debt (grade : Graded G d) (step : Step G live q r) :
    debt G d r + 1 = debt G d q := by
  cases step with
  | @hop u v h edge _ gate =>
    have loss := debt_dec (q := q) (s := u) G d (by omega)
    rw [debt_inc, Nat.add_assoc, ← grade.1 edge]
    exact loss
  | @out u h _ port gate =>
    have loss := debt_dec (q := q) (s := u) G d (by omega)
    rw [grade.2 port] at loss
    exact loss

theorem walk_debt (grade : Graded G d) (w : Walk G live q r k) :
    debt G d r + k = debt G d q := by
  induction w with
  | refl => rfl
  | more step _ ih => rw [← Nat.add_assoc, ih, step_debt grade step]

/-- A trace interleaves accepted additions at s with successful transitions.
The indices a and k count additions and transitions, respectively. -/
inductive Trace (G : Net V) (live : Bool) (s : V) : Q V → Q V → Nat → Nat → Prop
| refl {q : Q V} : Trace G live s q q 0 0
| add {q r : Q V} {a k : Nat} (tail : Trace G live s (inc q s) r a k) :
    Trace G live s q r (a + 1) k
| move {q p r : Q V} {a k : Nat} (step : Step G live q p) (tail : Trace G live s p r a k) :
    Trace G live s q r a (k + 1)

theorem trace_debt (grade : Graded G d) (t : Trace G live s q r a k) :
    debt G d r + k = debt G d q + a * d s := by
  induction t with
  | refl => simp
  | add _ ih =>
    rw [ih, debt_inc, Nat.succ_mul]
    omega
  | move step _ ih =>
    have loss := step_debt grade step
    omega

theorem return_cost (grade : Graded G d) (t : Trace G live s q q a k) :
    k = a * d s :=
  Nat.add_left_cancel (trace_debt grade t)

/-- A closed fill followed by a live recovery back to q spends exactly
the debt introduced by the accepted additions. -/
theorem recovery_cost (grade : Graded G d) (fill : Trace G false s q r a k)
    (recovery : Walk G true r q j) : k + j = a * d s := by
  have before := trace_debt grade fill
  have after := walk_debt grade recovery
  omega

end Pressure

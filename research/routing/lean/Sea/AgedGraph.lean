import Std

/-!
# Integer weights for matching with delayed mask reports

P is the copy weight. R is the redraw weight. On a stretch where
the observed projection stays fixed, replace R by the weight Q of
redraws preserving that projection. The prior and fresh numerators
in a posterior calculation have a common denominator.
-/

namespace Routing.AgedGraph

def fresh (P R : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => P * fresh P R n + R * (P+R)^n

theorem splitMass (P R n : Nat) :
    P^n + fresh P R n = (P+R)^n := by
  induction n with
  | zero => simp [fresh]
  | succ n ih =>
    rw [fresh, Nat.pow_succ, Nat.pow_succ (P+R), Nat.mul_add]
    have h := congrArg (fun t => P*t) ih
    simp only [Nat.mul_add, Nat.mul_comm] at h ⊢
    omega

def posterior (P R old new : Nat) : Nat → Nat
  | 0 => old
  | n+1 => P * posterior P R old new n + R * (P+R)^n * new

/-- An unchanged observation word has mass (P+Q)^n. Its unnormalized
posterior is the mixture below. Q=R gives the no-observation window. -/
theorem silent (P Q old new n : Nat) :
    posterior P Q old new n = P^n * old + fresh P Q n * new := by
  induction n with
  | zero => simp [posterior, fresh]
  | succ n ih =>
    rw [posterior, fresh, ih, Nat.pow_succ]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega

/-- The mass for histories that change projection but come back to
the starting projection is nonnegative. R times the silent mass is
bounded by R times the probability weight of ending there. -/
theorem changedReturn (P R Q n : Nat) (h : Q ≤ R) :
    R*(P+Q)^n ≤ R*P^n + Q*fresh P R n := by
  induction n with
  | zero => simp [fresh]
  | succ n ih =>
    have h₁ := Nat.mul_le_mul_left P ih
    have h₂ := Nat.mul_le_mul_left (Q*R)
      (Nat.pow_le_pow_left (Nat.add_le_add_left h P) n)
    rw [Nat.pow_succ, Nat.pow_succ P, fresh]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm] at h₁ h₂ ⊢
    omega

/-- Sum over every ending projection other than the starting one,
and add the changed-and-returned mass, to recover the complement
of the silent word. -/
theorem partition (P R Q n : Nat) (h : Q ≤ R) :
    R*(P+Q)^n + (R*P^n + Q*fresh P R n - R*(P+Q)^n) +
      (R-Q)*fresh P R n = R*(P+R)^n := by
  have a := changedReturn P R Q n h
  have b := Nat.mul_le_mul_right (fresh P R n) h
  have c := congrArg (fun t => R*t) (splitMass P R n)
  simp only [Nat.sub_mul, Nat.mul_add] at c ⊢
  omega

variable {α : Type}

def score (P R L H n : Nat) (live : α → Bool) (xs : List α) :=
  (xs.map fun x => posterior P R (if live x then L+H else 0) L n).sum

/-- Each assignment has common marginal availability L/(L+H).
Lists can be edges, with live testing the assigned relay. -/
theorem matchingValue (P R L H n : Nat) (live : α → Bool) (xs : List α) :
    score P R L H n live xs =
      fresh P R n*L*xs.length + P^n*(L+H)*xs.countP live := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih =>
    unfold score at *
    rw [List.map_cons, List.sum_cons, ih, silent, List.countP_cons, List.length_cons]
    cases hx : live x <;> simp [hx, Nat.mul_add] <;> omega

def beta (P R L H n : Nat) := P^n*(L+H) + fresh P R n*L
def denom (P R L H n : Nat) := (P+R)^n * (L+H)

theorem complement (P R L H n : Nat) :
    denom P R L H n = beta P R L H n + fresh P R n*H := by
  unfold denom beta
  rw [← splitMass P R n, Nat.add_mul, Nat.mul_add (fresh P R n)]
  omega

theorem ceiling (P R L H n : Nat) (live : α → Bool) (xs : List α) :
    score P R L H n live xs ≤ beta P R L H n * xs.length := by
  rw [matchingValue]
  unfold beta
  rw [Nat.add_mul]
  have h := Nat.mul_le_mul_left (P^n*(L+H))
    (List.countP_le_length (p := live) (l := xs))
  omega

/-- A row may encode an entire public history and a private seed.
Use one row per slot so that a lost setup is absent from sent. -/
theorem history {σ : Type} (P R L H n : Nat) (rows : List σ)
    (mass : σ → Nat) (live : σ → α → Bool) (sent : σ → List α) :
    (rows.map fun h => mass h * score P R L H n (live h) (sent h)).sum ≤
    beta P R L H n * (rows.map fun h => mass h * (sent h).length).sum := by
  induction rows with
  | nil => simp
  | cons h hs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add]
    apply Nat.add_le_add _ ih
    have step := Nat.mul_le_mul_left (mass h) (ceiling P R L H n (live h) (sent h))
    rw [Nat.mul_left_comm] at step
    exact step

/-- An augmenting path preserves every already matched relay.
Only the resulting growth and nondecrease of live count are assumed. -/
theorem simultaneous (feasible : List α → Prop) (live : α → Bool) (m M : Nat)
    (size : ∀ xs, feasible xs → xs.length ≤ m)
    (cap : ∀ xs, feasible xs → xs.countP live ≤ M)
    (grow : ∀ xs, feasible xs → xs.length < m →
      ∃ ys, feasible ys ∧ xs.length < ys.length ∧ xs.countP live ≤ ys.countP live)
    (start : ∃ xs, feasible xs ∧ xs.countP live = M) :
    ∃ xs, feasible xs ∧ xs.length = m ∧ xs.countP live = M := by
  suffices aux : ∀ k xs, feasible xs → xs.countP live = M → m ≤ xs.length+k →
      ∃ ys, feasible ys ∧ ys.length = m ∧ ys.countP live = M by
    obtain ⟨xs,hx,eq⟩ := start
    exact aux m xs hx eq (by omega)
  intro k
  induction k with
  | zero =>
    intro xs hx eq len
    have := size xs hx
    exact ⟨xs,hx,by omega,eq⟩
  | succ k ih =>
    intro xs hx eq len
    have := size xs hx
    by_cases done : xs.length = m
    · exact ⟨xs,hx,done,eq⟩
    obtain ⟨ys,hy,more,keep⟩ := grow xs hx (by omega)
    have := cap ys hy
    exact ih ys hy (by omega) (by omega)

theorem optimum (P R L H n : Nat) (feasible : List α → Prop)
    (live : α → Bool) (m M : Nat)
    (size : ∀ xs, feasible xs → xs.length ≤ m)
    (cap : ∀ xs, feasible xs → xs.countP live ≤ M)
    (grow : ∀ xs, feasible xs → xs.length < m →
      ∃ ys, feasible ys ∧ xs.length < ys.length ∧ xs.countP live ≤ ys.countP live)
    (start : ∃ xs, feasible xs ∧ xs.countP live = M) :
    let value := fresh P R n*L*m + P^n*(L+H)*M
    (∀ xs, feasible xs → score P R L H n live xs ≤ value) ∧
      ∃ xs, feasible xs ∧ score P R L H n live xs = value := by
  constructor
  · intro xs hx
    rw [matchingValue]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (size xs hx))
      (Nat.mul_le_mul_left _ (cap xs hx))
  · obtain ⟨xs,hx,a,b⟩ := simultaneous feasible live m M size cap grow start
    exact ⟨xs,hx,by rw [matchingValue, a, b]⟩

/-- From a bound on live first hops and an upper bound X on blocked
admissions, recover the extra rejection charge. Y, J, U are respectively
admissions, rejected first hops and live first hops. -/
theorem rejection {D B W Y J U X : Nat} (total : D = B+W)
    (live : D*U ≤ B*(Y+J)) (blocked : Y ≤ U+X) :
    W*Y ≤ B*J + D*X := by
  have a := Nat.mul_le_mul_left D blocked
  have b := congrArg (fun t => t*Y) total
  simp only [Nat.mul_add, Nat.add_mul] at live a b
  omega

/-- With s=L/S and beta=B/D the lower cost coefficient becomes
1/s + 1/beta. E is the error in the original cost inequality. -/
theorem premium {D B L S Y J U X T E : Nat}
    (live : D*U ≤ B*(Y+J)) (blocked : Y ≤ U+X)
    (cost : (L+S)*Y + L*J ≤ L*(T+E)) :
    (S*B+L*D)*Y ≤ L*B*(T+E)+L*D*X := by
  have a := Nat.mul_le_mul_left (L*D) blocked
  have b := Nat.mul_le_mul_left L live
  have c := Nat.mul_le_mul_left B cost
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm] at a b c ⊢
  omega

end Routing.AgedGraph

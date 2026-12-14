import Std

/-!
# Extending a finite Bellman drift certificate

Every candidate row has total weight W. Signed values at horizon h use
denominator W^h. A single statewise check on consecutive value vectors
therefore propagates to every longer horizon. The choice of a row may
change at every minimization.
-/

namespace Routing.BellmanDrift

variable {S : Type}

structure Term (S : Type) where
  weight : Nat
  cost : Int
  dest : S

abbrev Row (S : Type) := List (Term S)

def mass : Row S → Int
  | [] => 0
  | t :: ts => t.weight + mass ts

def score (scale : Int) (v : S → Int) : Row S → Int
  | [] => 0
  | t :: ts => t.weight * (t.cost * scale + v t.dest) + score scale v ts

/-- A nonempty minimum. The first row is a candidate in its own right. -/
def minimum (f : Row S → Int) (a : Row S) : List (Row S) → Int
  | [] => f a
  | b :: bs => min (f b) (minimum f a bs)

structure Kernel (S : Type) where
  W : Nat
  first : S → Row S
  rest : S → List (Row S)
  uniform : ∀ s r, r ∈ first s :: rest s → mass r = W

/-- The same shift is multiplied by the mass of each row. -/
theorem score_bound (scale c d : Int) (v u : S → Int)
    (h : ∀ s, c * v s + d ≤ u s) (r : Row S) :
    c * score scale v r + mass r * d ≤ score (c * scale) u r := by
  induction r with
  | nil => simp [score, mass]
  | cons t ts ih =>
    have ht := Int.mul_le_mul_of_nonneg_left
      (Int.add_le_add_left (h t.dest) (t.cost * (c * scale))) (Int.ofNat_nonneg t.weight)
    have both := Int.add_le_add ht ih
    simp only [score, mass, Int.mul_add, Int.add_mul, Int.mul_comm, Int.mul_assoc,
      Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm] at both ⊢
    exact both

private theorem minimum_bound (f g : Row S → Int) (c d : Int) (hc : 0 ≤ c)
    (a : Row S) (bs : List (Row S)) (h : ∀ r, r ∈ a :: bs → c * f r + d ≤ g r) :
    c * minimum f a bs + d ≤ minimum g a bs := by
  induction bs with
  | nil => exact h a (List.mem_cons_self ..)
  | cons b bs ih =>
    rw [minimum, minimum, Int.le_min]
    constructor
    · exact Int.le_trans (Int.add_le_add_right
        (Int.mul_le_mul_of_nonneg_left (Int.min_le_left ..) hc) _)
        (h b (by simp))
    · apply Int.le_trans (Int.add_le_add_right
        (Int.mul_le_mul_of_nonneg_left (Int.min_le_right ..) hc) _)
      exact ih (fun r hr => h r (by
        simp only [List.mem_cons] at hr ⊢
        exact hr.imp_right Or.inr))

namespace Kernel

variable (K : Kernel S)

def value (K : Kernel S) : Nat → S → Int
  | 0, _ => 0
  | h+1, s =>
    minimum (score ((K.W : Int)^h) (K.value h)) (K.first s) (K.rest s)

/-- The drift on the next pair of vectors is at least W times the old
drift in integer numerators. -/
theorem step (h : Nat) (d : Int)
    (hd : ∀ s, K.W * K.value h s + d ≤ K.value (h+1) s) (s : S) :
    K.W * K.value (h+1) s + K.W * d ≤ K.value (h+2) s := by
  rw [value, value]
  apply minimum_bound _ _ _ _ (Int.ofNat_nonneg _)
  intro r hr
  have lift := score_bound ((K.W : Int)^h) K.W d _ _ hd r
  rw [K.uniform s r hr, Int.mul_comm (K.W : Int) ((K.W : Int)^h), ← Int.pow_succ] at lift
  exact lift

theorem successive (h : Nat) (d : Int)
    (hd : ∀ s, K.W * K.value h s + d ≤ K.value (h+1) s) (n : Nat) (s : S) :
    K.W * K.value (h+n) s + (K.W : Int)^n * d ≤ K.value (h+n+1) s := by
  induction n generalizing s with
  | zero => simpa using hd s
  | succ n ih =>
    have hs := K.step (h+n) ((K.W : Int)^n * d) ih s
    rw [← Int.mul_assoc, Int.mul_comm (K.W : Int) ((K.W : Int)^n), ← Int.pow_succ] at hs
    exact hs

/-- After division by W^(h+1+n) this adds n times d / W^(h+1)
to the baseline state value at h+1. -/
theorem propagate (h : Nat) (d : Int)
    (hd : ∀ s, K.W * K.value h s + d ≤ K.value (h+1) s) (n : Nat) (s : S) :
    (K.W : Int)^n * (K.value (h+1) s + n * d) ≤ K.value (h+1+n) s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := K.successive h d hd (n+1) s
    rw [show h + (n+1) = h+1+n by omega] at hs
    have lower := Int.le_trans (Int.add_le_add_right
      (Int.mul_le_mul_of_nonneg_left ih (Int.ofNat_nonneg K.W)) _) hs
    simpa only [Int.pow_succ, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.mul_one,
      Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_assoc] using lower

/-- Average over initial states with any nonnegative weights. The initial
row's costs are ignored, so its mass can differ from the transition mass. -/
theorem initial (h : Nat) (d : Int)
    (hd : ∀ s, K.W * K.value h s + d ≤ K.value (h+1) s) (n : Nat) (μ : Row S) :
    (K.W : Int)^n * (score 0 (K.value (h+1)) μ + mass μ * (n * d)) ≤
      score 0 (K.value (h+1+n)) μ := by
  have lift (s : S) := K.propagate h d hd n s
  simp only [Int.mul_add] at lift
  have hh := score_bound 0 ((K.W : Int)^n) ((K.W : Int)^n * (n * d)) _ _ lift μ
  rw [Int.mul_zero, Int.mul_left_comm (mass μ), ← Int.mul_add] at hh
  exact hh

end Kernel
end Routing.BellmanDrift

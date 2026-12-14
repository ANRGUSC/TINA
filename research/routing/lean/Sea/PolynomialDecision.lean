import Std

/-!
# Interval certificates for policies with polynomial costs

At local coordinate t = y/(x+y), evaluation returns the Bernstein polynomial
multiplied by (x+y)^n. Signed coefficients can encode losses, savings or
cross products of pooled costs. No division or rounding occurs. All choices
at a given parameter are made *before* averaging over later observations.
-/

namespace Routing.Polynomial

abbrev Row := Nat → Int

def tail (a : Row) : Row := fun i => a (i+1)

/-- Only entries 0 through n of the row are used. -/
def eval (x y : Nat) : Nat → Row → Int
  | 0, a => a 0
  | n+1, a => (x : Int) * eval x y n a + (y : Int) * eval x y n (tail a)

variable {n x y u v : Nat} {a b : Row}

theorem eval_mono (x y : Nat) (h : ∀ i ≤ n, a i ≤ b i) :
    eval x y n a ≤ eval x y n b := by
  induction n generalizing a b with
  | zero => exact h _ (Nat.le_refl _)
  | succ n ih =>
    rw [eval, eval]
    apply Int.add_le_add
    · exact Int.mul_le_mul_of_nonneg_left (ih (fun i hi => h i (by omega))) (Int.ofNat_nonneg _)
    · exact Int.mul_le_mul_of_nonneg_left
        (ih (fun i hi => h (i+1) (by omega))) (Int.ofNat_nonneg _)

theorem eval_congr (x y : Nat) (h : ∀ i ≤ n, a i = b i) :
    eval x y n a = eval x y n b :=
  Int.le_antisymm (eval_mono x y (fun i hi => by have := h i hi; omega))
    (eval_mono x y (fun i hi => by have := h i hi; omega))

private theorem eval_zero (x y n : Nat) : eval x y n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eval]; change (x : Int) * eval x y n (fun _ => 0) + (y : Int) * eval x y n (fun _ => 0) = _; simp [ih]

theorem eval_add (x y n : Nat) (a b : Row) :
    eval x y n (fun k => a k + b k) = eval x y n a + eval x y n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [eval, eval, eval, ih, show tail (fun k => a k + b k) =
      (fun k => tail a k + tail b k) from rfl, ih, Int.mul_add, Int.mul_add]
    omega

private theorem strict_end (h : ∀ i ≤ n, a i ≤ b i)
    (hs : (0 < x ∧ a 0 < b 0) ∨ (0 < y ∧ a n < b n)) :
    eval x y n a < eval x y n b := by
  induction n generalizing a b with
  | zero => simp only [eval]; omega
  | succ n ih =>
    have hl : ∀ i ≤ n, a i ≤ b i := fun i hi => h i (by omega)
    have hr : ∀ i ≤ n, tail a i ≤ tail b i := fun i hi => h (i+1) (by omega)
    rw [eval, eval]
    rcases hs with ⟨hx, h0⟩ | ⟨hy, hn⟩
    · exact Int.add_lt_add_of_lt_of_le
        (Int.mul_lt_mul_of_pos_left (ih hl (Or.inl ⟨hx, h0⟩)) (by omega))
        (Int.mul_le_mul_of_nonneg_left (eval_mono x y hr) (by omega))
    · exact Int.add_lt_add_of_le_of_lt
        (Int.mul_le_mul_of_nonneg_left (eval_mono x y hl) (by omega))
        (Int.mul_lt_mul_of_pos_left (ih hr (Or.inr ⟨hy, hn⟩)) (by omega))

theorem eval_positive (hp : 0 < x+y) (h : ∀ i ≤ n, 0 ≤ a i)
    (h0 : 0 < a 0) (hn : 0 < a n) : 0 < eval x y n a := by
  rw [← eval_zero x y n]
  apply strict_end h
  omega

theorem eval_negative (hp : 0 < x+y) (h : ∀ i ≤ n, a i ≤ 0)
    (h0 : a 0 < 0) (hn : a n < 0) : eval x y n a < 0 := by
  rw [← eval_zero x y n]
  apply strict_end h
  omega

/-- Scaling both weights scales the numerator by the degree-th power. -/
theorem rescale (x y k n : Nat) (a : Row) :
    eval (x*k) (y*k) n a = (k : Int)^n * eval x y n a := by
  induction n generalizing a with
  | zero => simp [eval]
  | succ n ih =>
    rw [eval, eval, ih, ih, Int.pow_succ, Int.mul_add, Int.ofNat_mul, Int.ofNat_mul]
    congr 1 <;> ac_rfl

def Falling (a : Row) (n : Nat) : Prop := ∀ i < n, a (i+1) < a i

private theorem move_right {A B : Int} (hs : x+y = u+v) (ht : y < v) (hab : B < A) :
    (u : Int)*A + (v : Int)*B < (x : Int)*A + (y : Int)*B := by
  let d := v-y
  have hd : (d : Int)*B < (d : Int)*A :=
    Int.mul_lt_mul_of_pos_left hab (by unfold d; omega)
  have hx : (x : Int) = u + (d : Int) := by unfold d; omega
  have hv : (v : Int) = y + (d : Int) := by unfold d; omega
  rw [hx, hv, Int.add_mul, Int.add_mul]
  omega

private theorem falling_same_scale (hs : x+y = u+v) (ht : y < v) (hf : Falling a n) :
    eval u v n a ≤ eval x y n a ∧ (0 < n → eval u v n a < eval x y n a) := by
  induction n generalizing a with
  | zero => simp [eval]
  | succ n ih =>
    have hl : Falling a n := fun i hi => hf i (by omega)
    have hr : Falling (tail a) n := fun i hi => hf (i+1) (by omega)
    have he : eval x y n (tail a) < eval x y n a := by
      apply strict_end (fun i hi => Int.le_of_lt (hf i (by omega)))
      rcases Nat.eq_zero_or_pos x with hx | hx
      · exact Or.inr ⟨by omega, hf n (by omega)⟩
      · exact Or.inl ⟨hx, hf 0 (by omega)⟩
    have hstrict : eval u v (n+1) a < eval x y (n+1) a := by
      rw [eval, eval]
      exact Int.lt_of_le_of_lt
        (Int.add_le_add (Int.mul_le_mul_of_nonneg_left (ih hl).1 (by omega))
          (Int.mul_le_mul_of_nonneg_left (ih hr).1 (by omega))) (move_right hs ht he)
    exact ⟨Int.le_of_lt hstrict, fun _ => hstrict⟩

/-- Strict decrease for any two distinct rational points in the interval.
The two denominators need not agree. -/
theorem strictly_decreasing (hn : 0 < n) (hf : Falling a n) (ht : y*u < v*x) :
    ((x+y : Nat) : Int)^n * eval u v n a < ((u+v : Nat) : Int)^n * eval x y n a := by
  rw [← rescale, ← rescale]
  apply (falling_same_scale _ _ hf).2 hn
  · rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_comm]
  · rw [Nat.mul_add, Nat.mul_add v, Nat.mul_comm y v]
    omega

/-! ## Two-stage decision tree -/

variable {A H U I J : Type}

/-- A finite menu. Duplicates are harmless. -/
structure Menu (A : Type) where
  first : A
  rest : List A
  cover : ∀ a, a ∈ first :: rest

private def pick (f : A → Int) (a : A) : List A → A
  | [] => a
  | b :: bs =>
    let r := pick f a bs
    if f b ≤ f r then b else r

private theorem pick_le (f : A → Int) (a : A) (bs : List A) (b : A) (hb : b ∈ a :: bs) :
    f (pick f a bs) ≤ f b := by
  induction bs with
  | nil => simp only [List.mem_singleton] at hb; simp [hb, pick]
  | cons c cs ih =>
    simp only [List.mem_cons] at hb
    have h : b = c ∨ b ∈ a :: cs := by simp only [List.mem_cons]; exact or_left_comm.mp hb
    simp only [pick]
    split <;> rcases h with rfl | hm
    · exact Int.le_refl _
    · exact Int.le_trans (by assumption) (ih hm)
    · omega
    · exact ih hm

def Menu.choose (m : Menu A) (f : A → Int) := pick f m.first m.rest

theorem Menu.minimal (m : Menu A) (f : A → Int) (b : A) : f (m.choose f) ≤ f b :=
  pick_le _ _ _ _ (m.cover b)

def tally (xs : List A) (f : A → Int) := (xs.map f).sum

private theorem tally_le (xs : List A) {f g : A → Int} (h : ∀ i, f i ≤ g i) :
    tally xs f ≤ tally xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih => exact Int.add_le_add (h a) ih

private theorem eval_tally (x y n : Nat) (xs : List A) (f : A → Row) :
    eval x y n (fun k => tally xs (fun i => f i k)) =
      tally xs (fun i => eval x y n (f i)) := by
  induction xs with
  | nil => exact eval_zero _ _ _
  | cons a xs ih =>
    change eval x y n (fun k => f a k + tally xs (fun i => f i k)) =
      eval x y n (f a) + tally xs (fun i => eval x y n (f i))
    rw [eval_add x y n (f a) (fun k => tally xs (fun i => f i k)), ih]

/-- The initial transcript determines the first choice. Each possible
update then determines a continuation. The first choice can be recovered
from the transcript by a fixed policy. -/
structure Policy (H U I J : Type) where
  first : H → I
  next : H → U → J

structure Tree (H U I J : Type) where
  roots : List H
  updates : H → List U
  initial : Menu I
  final : Menu J
  offset : Row
  cost : H → I → U → J → Row

variable (T : Tree H U I J)

def Tree.objective (F : Row → Int) (π : Policy H U I J) : Int :=
  F T.offset + tally T.roots (fun h => tally (T.updates h)
    (fun u => F (T.cost h (π.first h) u (π.next h u))))

def Tree.respond (F : Row → Int) (h : H) (i : I) (u : U) : J :=
  T.final.choose (fun j => F (T.cost h i u j))

def Tree.branch (F : Row → Int) (h : H) (i : I) : Int :=
  tally (T.updates h) (fun u => F (T.cost h i u (T.respond F h i u)))

def Tree.plan (F : Row → Int) : Policy H U I J :=
  let start := fun h => T.initial.choose (T.branch F h)
  ⟨start, fun h => T.respond F h (start h)⟩

/-- Bellman minimization works for a coefficient, evaluation at a parameter,
or any other scalar score on the leaf rows. -/
theorem Tree.minimizes (F : Row → Int) (π : Policy H U I J) :
    T.objective F (T.plan F) ≤ T.objective F π := by
  apply Int.add_le_add (Int.le_refl _)
  apply tally_le
  intro h
  apply Int.le_trans (T.initial.minimal (T.branch F h) (π.first h))
  apply tally_le
  intro u
  exact T.final.minimal (fun j => F (T.cost h (π.first h) u j)) (π.next h u)

/-- Coefficient row for a single legal policy. -/
def Tree.row (π : Policy H U I J) : Row :=
  fun k => T.objective (fun a => a k) π

/-- Each entry can use a different minimizing policy. -/
def Tree.lower : Row :=
  fun k => T.row (T.plan (fun a => a k)) k

def Tree.optimum (x y n : Nat) : Int :=
  T.objective (eval x y n) (T.plan (eval x y n))

theorem Tree.coefficient_min (k : Nat) (π : Policy H U I J) : T.lower k ≤ T.row π k :=
  T.minimizes (fun a => a k) π

theorem Tree.evaluate (x y n : Nat) (π : Policy H U I J) :
    eval x y n (T.row π) = T.objective (eval x y n) π := by
  unfold Tree.row Tree.objective
  rw [eval_add x y n T.offset]
  let f := fun h u => T.cost h (π.first h) u (π.next h u)
  rw [eval_tally x y n T.roots
    (fun h k => tally (T.updates h) (fun u => f h u k))]
  simp only [eval_tally x y n _ (f _)]
  rfl

theorem Tree.attain (x y n : Nat) :
    eval x y n (T.row (T.plan (eval x y n))) = T.optimum x y n :=
  T.evaluate _ _ _ _

/-- The lower row is a relaxation. Any one legal policy gives an upper
row even if its selection heuristic was unrelated to the parameter. -/
theorem Tree.bounds (x y n : Nat) (π : Policy H U I J) :
    eval x y n T.lower ≤ T.optimum x y n ∧ T.optimum x y n ≤ eval x y n (T.row π) := by
  constructor
  · rw [← T.attain]
    exact eval_mono x y (fun k _ => T.coefficient_min k _)
  · rw [T.evaluate]
    exact T.minimizes _ _

/-- All policies have positive cost on this closed interval. -/
theorem Tree.positive (hp : 0 < x+y) (h : ∀ i ≤ n, 0 ≤ T.lower i)
    (h0 : 0 < T.lower 0) (hn : 0 < T.lower n) :
    0 < T.optimum x y n :=
  Int.lt_of_lt_of_le (eval_positive hp h h0 hn)
    (T.bounds x y n (T.plan (eval x y n))).1

/-- One feasible negative row is enough for a negative optimum. -/
theorem Tree.negative (π : Policy H U I J) (hp : 0 < x+y) (h : ∀ i ≤ n, T.row π i ≤ 0)
    (h0 : T.row π 0 < 0) (hn : T.row π n < 0) : T.optimum x y n < 0 :=
  Int.lt_of_le_of_lt (T.bounds x y n π).2 (eval_negative hp h h0 hn)

/-- Matching coefficients exhibit a *single* optimal policy on the whole
interval, including its endpoints. -/
theorem Tree.exact_row (π : Policy H U I J) (he : ∀ k ≤ n, T.lower k = T.row π k)
    (x y : Nat) :
    T.optimum x y n = eval x y n T.lower ∧ T.optimum x y n = eval x y n (T.row π) := by
  have h := T.bounds x y n π
  have e := eval_congr x y he
  omega

theorem Tree.decreasing (π : Policy H U I J) (he : ∀ k ≤ n, T.lower k = T.row π k)
    (hn : 0 < n) (hf : Falling T.lower n) (ht : y*u < v*x) :
    ((x+y : Nat) : Int)^n * T.optimum u v n <
    ((u+v : Nat) : Int)^n * T.optimum x y n := by
  rw [(T.exact_row π he u v).1, (T.exact_row π he x y).1]
  exact strictly_decreasing hn hf ht

/-- If the optimum reaches zero or below, it is strictly negative at
every later rational parameter. In particular there is at most one zero. -/
theorem Tree.single_crossing (π : Policy H U I J) (he : ∀ k ≤ n, T.lower k = T.row π k)
    (hn : 0 < n) (hf : Falling T.lower n) (ht : y*u < v*x) (h : T.optimum x y n ≤ 0) :
    T.optimum u v n < 0 := by
  have h1 := T.decreasing π he hn hf ht
  have p : 0 < x+y := by
    by_cases hx : x = 0
    · simp [hx] at ht
    · omega
  have q : 0 < u+v := by
    by_cases hv : v = 0
    · simp [hv] at ht
    · omega
  have h2 := Int.mul_nonpos_of_nonneg_of_nonpos
    (Int.le_of_lt (Int.pow_pos (m := n) (Int.ofNat_lt.mpr q))) h
  apply Int.lt_of_not_ge
  intro hs
  have h3 := Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (m := n) (Int.ofNat_lt.mpr p))) hs
  omega

theorem endpoints (n : Nat) (a : Row) :
    eval 1 0 n a = a 0 ∧ eval 0 1 n a = a n := by
  induction n generalizing a with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [eval, eval, (ih a).1, (ih (tail a)).2]
    simp [tail]

theorem Tree.bracket (π : Policy H U I J) (he : ∀ k ≤ n, T.lower k = T.row π k)
    (h₀ : 0 < T.lower 0) (h₁ : T.lower n < 0) :
    0 < T.optimum 1 0 n ∧ T.optimum 0 1 n < 0 := by
  rw [(T.exact_row π he 1 0).1, (T.exact_row π he 0 1).1,
      (endpoints n T.lower).1, (endpoints n T.lower).2]
  exact ⟨h₀, h₁⟩

/-! ## Exact subdivision

At level k of the midpoint construction adjacent entries have been
summed k times. Multiplication by 2^(n-k) clears the common denominator
2^n on both new control polygons. The identities hold for an arbitrary
row, so they may be used separately on every leaf and on the offset.
-/

def left (n : Nat) (a : Row) : Row :=
  fun k => 2^(n-k) * eval 1 1 k a

def right (n : Nat) (a : Row) : Row :=
  fun k => 2^k * eval 1 1 (n-k) (fun j => a (k+j))

private def blend (a : Row) : Row := fun i => a i + tail a i

private theorem eval_blend (x y n : Nat) (a : Row) :
    eval x y n (blend a) = eval x y n a + eval x y n (tail a) :=
  eval_add x y n a (tail a)

private theorem adjacent (n : Nat) (a : Row) :
    eval 1 1 (n+1) a = eval 1 1 n (blend a) := by
  rw [eval, eval_blend]
  simp

private theorem eval_twice (x y n : Nat) (a : Row) :
    eval x y n (fun i => 2*a i) = 2 * eval x y n a := by
  rw [show (fun i => 2*a i) = (fun i => a i + a i) by funext i; omega,
      eval_add x y n a a]
  omega

private theorem times_two (k : Nat) (z : Int) :
    2^(k+1)*z = 2*(2^k*z) := by
  rw [Int.pow_succ]
  ac_rfl

private theorem left_step (n : Nat) (a : Row) :
    (∀ k ≤ n, left (n+1) a k = 2 * left n a k) ∧
    tail (left (n+1) a) = left n (blend a) := by
  constructor
  · intro k hk
    unfold left
    rw [show n+1-k = n-k+1 by omega, times_two]
  · funext k
    simp only [tail, left, Nat.add_sub_add_right, adjacent k a]

private theorem right_step (n : Nat) (a : Row) :
    (∀ k ≤ n, right (n+1) a k = right n (blend a) k) ∧
    tail (right (n+1) a) = (fun i => 2 * right n (tail a) i) := by
  constructor
  · intro k hk
    unfold right
    rw [show n+1-k = n-k+1 by omega, adjacent]
    rfl
  · funext k
    simp only [tail, right, Nat.add_sub_add_right, Nat.succ_add, times_two]

/-- On the left half the original coordinate is y / (2(x+y)). -/
theorem left_half (x y n : Nat) (a : Row) :
    eval x y n (left n a) = eval (2*x+y) y n a := by
  induction n generalizing a with
  | zero => simp [eval, left]
  | succ n ih =>
    rw [eval, eval, eval_congr x y (left_step n a).1, eval_twice,
      (left_step n a).2, ih, ih, eval_blend, Int.ofNat_add, Int.ofNat_mul,
      Int.mul_add (y : Int), Int.add_mul, Int.add_assoc]
    congr 1 <;> ac_rfl

/-- On the right half the original coordinate is (x+2y) / (2(x+y)). -/
theorem right_half (x y n : Nat) (a : Row) :
    eval x y n (right n a) = eval x (x+2*y) n a := by
  induction n generalizing a with
  | zero => simp [eval, right]
  | succ n ih =>
    rw [eval, eval, eval_congr x y (right_step n a).1,
      (right_step n a).2, eval_twice, ih, ih, eval_blend, Int.ofNat_add, Int.ofNat_mul,
      Int.mul_add (x : Int), Int.add_mul, Int.add_assoc]
    congr 2 <;> ac_rfl

end Routing.Polynomial

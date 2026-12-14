import Std

/-!
# Propagating errors without dividing by report probabilities

The report matrix can have varying row mass. Every control changes the
destination memory but uses the same weights on destination reports.
A left invariant measure protects an average of reportwise bounds.
-/

namespace Routing.RareReports

variable {Q S A : Type}

def dot : List Q → (Q → Nat) → (Q → Int) → Int
  | [], _, _ => 0
  | x :: xs, w, f => w x * f x + dot xs w f

theorem dot_add (xs : List Q) (w : Q → Nat) (f g : Q → Int) :
    dot xs w (fun x => f x + g x) = dot xs w f + dot xs w g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [dot, dot, dot, Int.mul_add, ih]
    omega

theorem dot_scale (xs : List Q) (w : Q → Nat) (f : Q → Int) (c : Int) :
    dot xs w (fun x => f x * c) = dot xs w f * c := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih => rw [dot, dot, ih, Int.add_mul, Int.mul_assoc]

theorem dot_upper (xs : List Q) (w : Q → Nat) {f g e : Q → Int}
    (h : ∀ x, f x ≤ g x + e x) : dot xs w f ≤ dot xs w g + dot xs w e := by
  rw [← dot_add]
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [dot, dot]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (h x) (Int.ofNat_nonneg _)) ih

structure Transport (Q : Type) where
  labels : List Q
  D : Nat
  alpha : Q → Nat
  H : Q → Q → Nat
  column : ∀ y, dot labels alpha (fun x => H x y) = (D : Int) * alpha y

def mean (K : Transport Q) (v : Q → Int) := dot K.labels K.alpha v

def move (K : Transport Q) (v : Q → Int) (q : Q) := dot K.labels (K.H q) v

/-- Summing the destination columns uses no hypothesis on the row sums. -/
theorem invariant (K : Transport Q) (v : Q → Int) :
    mean K (move K v) = K.D * mean K v := by
  suffices ∀ ys : List Q,
      mean K (fun x => dot ys (K.H x) v) = K.D * dot ys K.alpha v from this K.labels
  intro ys
  induction ys with
  | nil =>
    have h := dot_scale K.labels K.alpha (fun _ => 1) 0
    simpa [dot, mean] using h
  | cons y ys ih =>
    unfold mean at ih ⊢
    simp only [dot]
    rw [dot_add, dot_scale, K.column, ih, Int.mul_add, Int.mul_assoc]

/-- For a zero-weight destination any state bearing that report suffices. -/
structure Graph (Q S A : Type) where
  label : S → Q
  dest : S → A → Q → S
  reports : ∀ s a q, label (dest s a q) = q
  fee : Nat → S → A → Int

def score (K : Transport Q) (G : Graph Q S A) (j : Nat) (u : S → Int) (s : S) (a : A) :=
  G.fee j s a + dot K.labels (K.H (G.label s)) (fun q => u (G.dest s a q))

/-- The exact backup uses zero allowance. The upper witness need not
be the same for the two value sequences. -/
def Check (K : Transport Q) (G : Graph Q S A) (j : Nat)
    (u next : S → Int) (r : Q → Int) : Prop :=
  ∀ s, (∀ a, next s ≤ score K G j u s a + r (G.label s)) ∧
       ∃ a, score K G j u s a ≤ next s + r (G.label s)

def Covered (G : Graph Q S A) (u v : S → Int) (e : Q → Int) : Prop :=
  ∀ s, u s ≤ v s + e (G.label s) ∧ v s ≤ u s + e (G.label s)

theorem score_upper (K : Transport Q) (G : Graph Q S A) (j : Nat)
    {u v : S → Int} {e : Q → Int} (h : ∀ s, u s ≤ v s + e (G.label s))
    (s : S) (a : A) :
    score K G j u s a ≤ score K G j v s a + move K e (G.label s) := by
  unfold score move
  rw [Int.add_assoc]
  apply Int.add_le_add_left
  apply dot_upper
  intro q
  simpa only [G.reports] using h (G.dest s a q)

theorem propagate (K : Transport Q) (G : Graph Q S A) (j : Nat)
    {u v u' v' : S → Int} {e r : Q → Int}
    (prev : Covered G u v e)
    (opt : Check K G j u u' (fun _ => 0)) (approx : Check K G j v v' r) :
    Covered G u' v' (fun q => move K e q + r q) := by
  intro s
  obtain ⟨minU,a,ha⟩ := opt s
  obtain ⟨minV,b,hb⟩ := approx s
  have uv := score_upper K G j (fun t => (prev t).1) s b
  have vu := score_upper K G j (fun t => (prev t).2) s a
  have exactLo := minU b
  have approxLo := minV a
  dsimp only at ha exactLo ⊢
  omega

/-- The common denominator at step j contains the factor D^j.
The residual r j is specified in the original units. -/
def envelope (K : Transport Q) (e : Q → Int) (r : Nat → Q → Int) : Nat → Q → Int
  | 0 => e
  | j+1 => fun q => move K (envelope K e r j) q + r j q * (K.D : Int)^(j+1)

def budget (K : Transport Q) (e : Q → Int) (r : Nat → Q → Int) : Nat → Int
  | 0 => mean K e
  | j+1 => budget K e r j + mean K (r j)

theorem averaged (K : Transport Q) (e : Q → Int) (r : Nat → Q → Int) (n : Nat) :
    mean K (envelope K e r n) = (K.D : Int)^n * budget K e r n := by
  induction n with
  | zero => simp [envelope, budget]
  | succ j ih =>
    rw [envelope, budget]
    unfold mean
    rw [dot_add, dot_scale]
    change mean K (move K (envelope K e r j)) + mean K (r j) * _ = _
    rw [invariant, ih, Int.mul_add, Int.pow_succ', Int.mul_assoc, Int.mul_comm (mean K (r j))]
    rfl

/-- Only checks through the requested horizon are needed. -/
theorem iterate (K : Transport Q) (G : Graph Q S A)
    (U V : Nat → S → Int) (e : Q → Int) (r : Nat → Q → Int) (n : Nat)
    (start : Covered G (U 0) (V 0) e)
    (opt : ∀ j, j < n → Check K G j (U j) (U (j+1)) (fun _ => 0))
    (approx : ∀ j, j < n → Check K G j (V j) (V (j+1))
      (fun q => r j q * (K.D : Int)^(j+1))) :
    Covered G (U n) (V n) (envelope K e r n) := by
  induction n with
  | zero => exact start
  | succ j ih =>
    have prev := ih (fun i hi => opt i (by omega)) (fun i hi => approx i (by omega))
    exact propagate K G j prev (opt j (by omega)) (approx j (by omega))

/-- A single initial state per report, averaged with the invariant weights. -/
theorem roots (K : Transport Q) (G : Graph Q S A) (root : Q → S)
    (tag : ∀ q, G.label (root q) = q)
    (u v : S → Int) (e : Q → Int) (r : Nat → Q → Int) (n : Nat)
    (h : Covered G u v (envelope K e r n)) :
    let a := mean K (u ∘ root)
    let b := mean K (v ∘ root)
    let d := (K.D : Int)^n * budget K e r n
    a ≤ b + d ∧ b ≤ a + d := by
  dsimp only
  rw [← averaged]
  constructor
  · apply dot_upper
    intro q
    simpa only [Function.comp_apply, tag] using (h (root q)).1
  · apply dot_upper
    intro q
    simpa only [Function.comp_apply, tag] using (h (root q)).2

/-- It suffices to bound the average residual at each step. -/
theorem certificate (K : Transport Q) (G : Graph Q S A) (root : Q → S)
    (tag : ∀ q, G.label (root q) = q)
    (U V : Nat → S → Int) (e : Q → Int) (r : Nat → Q → Int) (n : Nat)
    (start : Covered G (U 0) (V 0) e)
    (opt : ∀ j, j < n → Check K G j (U j) (U (j+1)) (fun _ => 0))
    (approx : ∀ j, j < n → Check K G j (V j) (V (j+1))
      (fun q => r j q * (K.D : Int)^(j+1)))
    (B C : Int) (base : mean K e ≤ B) (step : ∀ j, j < n → mean K (r j) ≤ C) :
    let a := mean K (U n ∘ root)
    let b := mean K (V n ∘ root)
    let d := (K.D : Int)^n * (B + n * C)
    a ≤ b + d ∧ b ≤ a + d := by
  have cap : ∀ i, i ≤ n → budget K e r i ≤ B + i * C := by
    intro i hi
    induction i with
    | zero => simpa [budget] using base
    | succ i ih =>
      have := ih (by omega)
      have := step i hi
      rw [budget, Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  have total := Int.mul_le_mul_of_nonneg_left (cap n (Nat.le_refl _))
    (Int.pow_nonneg (m := n) (Int.ofNat_nonneg K.D))
  have h := roots K G root tag (U n) (V n) e r n (iterate K G U V e r n start opt approx)
  dsimp only at h ⊢
  omega

/-! ## The three-date calendar, with A as the high bit -/

abbrev Report := Fin 8 × Fin 4 × Fin 2

def labels : List Report :=
  (List.finRange 8).flatMap fun z =>
    (List.finRange 4).flatMap fun ab => (List.finRange 2).map fun a => (z,ab,a)

def alpha (x : Report) : Nat := if x.1 = 0 ∨ x.1 = 7 then 1 else 5

def compatible (x y : Report) : Bool :=
  decide (x.2.1.val = y.1.val / 2 ∧ x.2.2.val = y.2.1.val / 2)

def copy (x y : Report) : Nat := if compatible x y && x.1 == y.1 then 32 else 0
def fresh (x y : Report) : Nat := if compatible x y then alpha y else 0

theorem mass : labels.length = 64 ∧ dot labels alpha (fun _ => 1) = 8 * 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem components : ∀ z : Fin 8, ∀ ab : Fin 4, ∀ a : Fin 2,
    let y := (z,ab,a)
    dot labels alpha (fun x => copy x y) = 32 * (alpha y : Int) ∧
    dot labels alpha (fun x => fresh x y) = 32 * (alpha y : Int) := by
  decide +kernel

/-- Arbitrary nonnegative copy and redraw weights with denominator 32(c+r). -/
def calendar (c r : Nat) : Transport Report where
  labels := labels
  D := 32*(c+r)
  alpha := alpha
  H x y := copy x y * c + fresh x y * r
  column y := by
    obtain ⟨co,fr⟩ := components y.1 y.2.1 y.2.2
    simp only [Int.natCast_add, Int.natCast_mul, dot_add, dot_scale, co, fr]
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rfl

theorem report_invariant (c r : Nat) (f : Report → Int) :
    mean (calendar c r) (move (calendar c r) f) =
      ((32*(c+r) : Nat) : Int) * mean (calendar c r) f := invariant _ _

theorem flat_residual (c r : Nat) (t : Int) :
    mean (calendar c r) (fun _ => t) = 8 * 32 * t := by
  have h := dot_scale labels alpha (fun _ => 1) t
  rw [mass.2] at h
  simpa only [Int.one_mul] using h

end Routing.RareReports

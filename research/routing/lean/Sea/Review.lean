import Std

/-!
# Repeated reviews with a fixed charge for changing route

A sign identifies the better of two routes at a review. The next observed
sign stays or flips with given weights conditional on the entire history,
independently of the action. Each review prices a whole held interval by
its conditional mean. This requires only additivity of costs. The realized
cost may be correlated with the next sign. There is no terminal route value.

Use a common cost unit, clearing denominators in the switching fee C.
At a stage of weight w, the conditional mean charge for the observed
route is base / w. Its opposite costs gain / w extra. The next sign
flips with probability flip / w, with w = 2 * flip + memory > 0.
-/
namespace Review

structure Stage where
  base : Nat
  gain : Nat
  flip : Nat
  memory : Nat
  deriving Repr

def Stage.stay (x : Stage) := x.flip + x.memory
def Stage.weight (x : Stage) := x.stay + x.flip

def mass : List Stage → Nat
  | [] => 1
  | x :: xs => x.weight * mass xs

theorem mass_pos (xs : List Stage) (h : ∀ x ∈ xs, 0 < x.weight) : 0 < mass xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    exact Nat.mul_pos (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- With the initial observation fixed, each full observed history gets
its own continuation. The two subplans may differ arbitrarily, even when
later signs or the installed routes coincide. -/
inductive Plan : Nat → Type
  | done : Plan 0
  | use {n} (route : Bool) (onStay onFlip : Plan n) : Plan (n+1)

def charge (C : Nat) (x : Stage) (old sign route : Bool) : Nat :=
  x.base + (if route = sign then 0 else x.gain) + (if route = old then 0 else C * x.weight)

/-- Multiply expected cost by the product of transition weights. The last
transition has no effect on the choice because both terminal costs are zero. -/
def cost (C : Nat) : (xs : List Stage) → Bool → Bool → Plan xs.length → Nat
  | [], _, _, .done => 0
  | x :: xs, old, sign, .use route p q =>
    charge C x old sign route * mass xs +
      x.stay * cost C xs route sign p + x.flip * cost C xs route (!sign) q

/-- Difference in optimal values between disagreement and agreement,
in units multiplied by the full remaining mass. -/
def gap (C : Nat) : List Stage → Nat
  | [] => 0
  | x :: xs => min (C * mass (x :: xs)) (x.gain * mass xs + x.memory * gap C xs)

/-- Cost of using the opposite route, before any switching fee. -/
def credit (C : Nat) (x : Stage) (xs : List Stage) : Nat :=
  x.gain * mass xs + x.memory * gap C xs

/-- Value with the installed route already aligned. -/
def aligned (C : Nat) : List Stage → Nat
  | [] => 0
  | x :: xs => x.base * mass xs + x.weight * aligned C xs + x.flip * gap C xs

def value (C : Nat) (xs : List Stage) (old sign : Bool) : Nat :=
  aligned C xs + if old = sign then 0 else gap C xs

theorem value_gap (C : Nat) (xs : List Stage) (sign : Bool) :
    value C xs (!sign) sign = value C xs sign sign + gap C xs := by
  simp [value]

theorem recursion (C : Nat) (x : Stage) (xs : List Stage) :
    gap C (x::xs) = min (C * mass (x::xs)) (credit C x xs) := rfl

/-- The two continuation values use the best remaining policy on each branch. -/
def first (C : Nat) (x : Stage) (xs : List Stage) (old sign route : Bool) : Nat :=
  charge C x old sign route * mass xs +
    x.stay * value C xs route sign + x.flip * value C xs route (!sign)

theorem first_exact (C : Nat) (x : Stage) (xs : List Stage) (old sign route : Bool) :
    first C x xs old sign route = aligned C (x::xs) +
      (if route = old then 0 else C * mass (x::xs)) +
      (if route = sign then 0 else credit C x xs) := by
  cases old <;> cases sign <;> cases route <;>
    simp only [first, aligned, charge, mass, credit, value, Stage.weight, Stage.stay,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.zero_mul, Nat.mul_zero] <;> omega

theorem first_bound (C : Nat) (x : Stage) (xs : List Stage) (old sign route : Bool) :
    value C (x::xs) old sign ≤ first C x xs old sign route := by
  rw [first_exact, value, recursion]
  cases old <;> cases sign <;> cases route <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> omega

/-- Stay on agreement. On disagreement break threshold ties toward the sign. -/
def choose (C : Nat) (x : Stage) (xs : List Stage) (old sign : Bool) : Bool :=
  if old = sign ∨ C * mass (x::xs) ≤ credit C x xs then sign else old

theorem first_attained (C : Nat) (x : Stage) (xs : List Stage) (old sign : Bool) :
    first C x xs old sign (choose C x xs old sign) = value C (x::xs) old sign := by
  rw [first_exact, value, recursion]
  by_cases same : old = sign
  · simp [choose, same]
  · simp only [choose, same, false_or, ↓reduceIte, Ne.symm same]
    split <;> simp only [same, Ne.symm same, ↓reduceIte] <;> omega

def optimal (C : Nat) : (xs : List Stage) → Bool → Bool → Plan xs.length
  | [], _, _ => .done
  | x :: xs, old, sign =>
    let route := choose C x xs old sign
    .use route (optimal C xs route sign) (optimal C xs route (!sign))

theorem lower (C : Nat) (xs : List Stage) (old sign : Bool) (p : Plan xs.length) :
    value C xs old sign ≤ cost C xs old sign p := by
  induction xs generalizing old sign with
  | nil => cases p; simp [cost, value, aligned, gap]
  | cons x xs ih =>
    cases p with
    | use route p q =>
      apply Nat.le_trans (first_bound C x xs old sign route)
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ih route sign p)) _)
        (Nat.mul_le_mul_left _ (ih route (!sign) q))

theorem attain (C : Nat) (xs : List Stage) (old sign : Bool) :
    cost C xs old sign (optimal C xs old sign) = value C xs old sign := by
  induction xs generalizing old sign with
  | nil => simp [cost, value, aligned, gap, optimal]
  | cons x xs ih =>
    rw [optimal, cost, ih, ih]
    exact first_attained C x xs old sign

/-- An action is optimal precisely when some pair of continuation plans
starting with it achieves the minimum over all full-history plans. -/
def CanChoose (C : Nat) (x : Stage) (xs : List Stage) (old sign route : Bool) : Prop :=
  ∃ p q : Plan xs.length, cost C (x::xs) old sign (.use route p q) = value C (x::xs) old sign

theorem canChoose_iff (C : Nat) (x : Stage) (xs : List Stage) (old sign route : Bool) :
    CanChoose C x xs old sign route ↔ first C x xs old sign route = value C (x::xs) old sign := by
  constructor
  · rintro ⟨p, q, h⟩
    apply Nat.le_antisymm _ (first_bound C x xs old sign route)
    rw [← h]
    exact Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (lower C xs route sign p)) _)
      (Nat.mul_le_mul_left _ (lower C xs route (!sign) q))
  · intro h
    refine ⟨optimal C xs route sign, optimal C xs route (!sign), ?_⟩
    rw [cost, attain, attain]
    exact h

theorem agree (C : Nat) (x : Stage) (xs : List Stage) (sign : Bool) :
    CanChoose C x xs sign sign sign := by
  rw [canChoose_iff, first_exact, value]
  simp

theorem gratuitous_iff (C : Nat) (x : Stage) (xs : List Stage) (sign : Bool) :
    CanChoose C x xs sign sign (!sign) ↔ C * mass (x::xs) = 0 ∧ credit C x xs = 0 := by
  rw [canChoose_iff, first_exact, value]
  simp
  omega

theorem switch_iff (C : Nat) (x : Stage) (xs : List Stage) (sign : Bool) :
    CanChoose C x xs (!sign) sign sign ↔ C * mass (x::xs) ≤ credit C x xs := by
  rw [canChoose_iff, first_exact, value, recursion]
  simp
  omega

theorem stay_iff (C : Nat) (x : Stage) (xs : List Stage) (sign : Bool) :
    CanChoose C x xs (!sign) sign (!sign) ↔ credit C x xs ≤ C * mass (x::xs) := by
  rw [canChoose_iff, first_exact, value, recursion]
  simp only [Bool.not_eq_self, ↓reduceIte]
  omega

/-! ## A finite family of tests for varying ages and holds -/

def retention : List Stage → Nat
  | [] => 1
  | x::xs => x.memory * retention xs

/-- Cumulative advantage of installing the observed route and holding it
through a prefix, multiplied by the prefix mass. -/
def cumulative : List Stage → Nat
  | [] => 0
  | x::xs => x.gain * mass xs + x.memory * cumulative xs

/-- A prefix ending strictly before the horizon also credits the
retained part of a switching fee. At the horizon there is no terminal fee. -/
def cut (C : Nat) (pre rest : List Stage) : Nat :=
  cumulative pre + retention pre * (if rest.isEmpty then 0 else C)

private theorem mass_append (xs ys : List Stage) :
    mass (xs ++ ys) = mass xs * mass ys := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [mass, ih, Nat.mul_assoc]

private theorem cut_step (C : Nat) (x : Stage) (pre rest : List Stage) :
    cut C (x::pre) rest * mass rest =
      x.gain * mass (pre ++ rest) + x.memory * (cut C pre rest * mass rest) := by
  simp only [cut, cumulative, retention, mass_append, Nat.add_mul, Nat.mul_add, Nat.mul_assoc,
    Nat.add_assoc]

private theorem gap_cut (C : Nat) (pre rest : List Stage) :
    gap C (pre ++ rest) ≤ cut C pre rest * mass rest := by
  induction pre with
  | nil =>
    cases rest with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      simp only [List.nil_append, cut, cumulative, retention, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, Nat.one_mul, Nat.zero_add]
      exact Nat.min_le_left _ _
  | cons x pre ih =>
    rw [List.cons_append, recursion, cut_step]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _)

private theorem gap_attains_cut (C : Nat) (xs : List Stage) :
    ∃ pre rest : List Stage, xs = pre ++ rest ∧ gap C xs = cut C pre rest * mass rest := by
  induction xs with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons x xs ih =>
    rw [recursion]
    rcases Nat.le_total (C * mass (x::xs)) (credit C x xs) with le | le
    · refine ⟨[], x::xs, rfl, ?_⟩
      simp [Nat.min_eq_left le, cut, cumulative, retention]
    · obtain ⟨pre, rest, rfl, h⟩ := ih
      refine ⟨x::pre, rest, rfl, ?_⟩
      rw [Nat.min_eq_right le, credit, cut_step, h]

/-- Unroll every possible clipping point of the Bellman recursion.
The first route change on disagreement is optimal iff every nonempty
prefix passes the corresponding test. The suffix may be empty. -/
theorem switch_cuts (C : Nat) (x : Stage) (xs : List Stage) (sign : Bool)
    (pos : ∀ y ∈ xs, 0 < y.weight) :
    CanChoose C x xs (!sign) sign sign ↔
      ∀ pre rest : List Stage, xs = pre ++ rest → C * mass (x::pre) ≤ cut C (x::pre) rest := by
  rw [switch_iff]
  constructor
  · rintro h pre rest rfl
    have hp := mass_pos rest (fun y hy => pos y (List.mem_append.mpr (.inr hy)))
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [Nat.mul_assoc C, ← mass_append, List.cons_append, cut_step]
    exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ (gap_cut C pre rest)) _)
  · intro h
    obtain ⟨pre, rest, rfl, eq⟩ := gap_attains_cut C xs
    have le := Nat.mul_le_mul_right (mass rest) (h pre rest rfl)
    rw [Nat.mul_assoc C, ← mass_append, List.cons_append, cut_step, ← eq] at le
    exact le

/-! ## Constant report age and arbitrary review intervals -/

/-- Divide by u^n to obtain the first n terms of the geometric series
with ratio r/u. All formulas below also cover r = u. -/
def geom (u r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => u^(n+1) + r * geom u r n

private theorem scale_sum (a : Nat) (xs : List Nat) :
    (xs.map (a * ·)).sum = a * xs.sum := by
  induction xs with
  | nil => simp
  | cons k ks ih => simp [ih, Nat.mul_add]

theorem geom_sum (u r n : Nat) :
    geom u r n = ((List.range n).map fun i => r^i * u^(n-i)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [geom, ih, ← scale_sum, List.range_succ_eq_map, List.map_cons, List.sum_cons]
    simp only [List.map_map, Function.comp_def, Nat.succ_sub_succ_eq_sub, Nat.pow_zero,
      Nat.one_mul, Nat.sub_zero, Nat.pow_succ' (m := r), Nat.mul_assoc]

theorem geom_add (u r L n : Nat) :
    geom u r (L+n) = geom u r L * u^n + r^L * geom u r n := by
  induction L with
  | zero => simp [geom]
  | succ L ih =>
    rw [Nat.succ_add, geom, ih, geom, Nat.add_mul, Nat.mul_add, Nat.pow_succ' (m := r),
      show u^(L+n+1) = u^(L+1)*u^n by rw [← Nat.pow_add, Nat.succ_add]]
    simp only [Nat.mul_assoc, Nat.add_assoc]

/-- The finite geometric identity, with no division at a frozen sign. -/
theorem geom_closed (u r n : Nat) :
    (u-r) * geom u r n = u * (u^n-r^n) := by
  have eq := (geom_add u r 1 n).symm.trans
    ((congrArg (geom u r) (Nat.add_comm 1 n)).trans (geom_add u r n 1))
  have h1 : geom u r 1 = u := by simp [geom]
  simp only [h1, Nat.pow_one, Nat.mul_zero, Nat.add_zero, Nat.mul_comm (geom u r n) u,
    Nat.mul_comm (r^n) u] at eq
  rw [Nat.sub_mul, Nat.mul_sub]
  omega

/-- L slots per review and N reviews give the usual product of two series. -/
theorem geom_blocks (u r L N : Nat) :
    u^L * geom u r (L*N) = geom u r L * geom (u^L) (r^L) N := by
  induction N with
  | zero => simp [geom]
  | succ N ih =>
    rw [Nat.mul_succ, Nat.add_comm (L*N), geom_add, geom, Nat.pow_succ',
        ← Nat.pow_mul, Nat.mul_add, Nat.mul_add (geom u r L), Nat.mul_left_comm (u^L) (r^L),
        ih]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem geom_le {u r : Nat} (hr : r ≤ u) (n : Nat) : geom u r n ≤ n * u^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [geom, Nat.succ_mul n, Nat.add_comm]
    apply Nat.add_le_add_right
    rw [Nat.pow_succ', Nat.mul_left_comm n]
    exact Nat.mul_le_mul hr ih

/-- When the one-step charge dominates the one-step gain plus the
discounted charge, no finite horizon has strictly greater value. -/
theorem saturation (u r D C n : Nat) (high : D*u + r*C ≤ C*u) :
    D * geom u r n ≤ C * u^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, Nat.mul_add, Nat.pow_succ', ← Nat.mul_assoc D, ← Nat.mul_assoc C,
      Nat.mul_left_comm D r]
    apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left r ih) _)
    rw [← Nat.mul_assoc r, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ high

theorem above_saturation {u : Nat} (hu : 0 < u) (r D C n : Nat) (high : D*u + r*C < C*u) :
    D * geom u r n < C * u^n := by
  cases n with
  | zero =>
    simp only [geom, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    exact Nat.pos_of_mul_pos_right (show 0 < C*u by omega)
  | succ n =>
    have le := saturation u r D C n (Nat.le_of_lt high)
    rw [geom, Nat.mul_add, Nat.pow_succ', ← Nat.mul_assoc D, ← Nat.mul_assoc C,
      Nat.mul_left_comm D r]
    apply Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left r le) _)
    rw [← Nat.mul_assoc r, ← Nat.add_mul]
    exact Nat.mul_lt_mul_of_pos_right high (Nat.pow_pos hu)

/-- A strictly clipped continuation can only occur below saturation.
In that case every positive current duration gives a strict advantage
to switching on disagreement, even with the continuation clipped. -/
private theorem under {u : Nat} (hu : 0 < u) (r D C L : Nat) (low : C*u < D*u + r*C) :
    C * u^L ≤ D * geom u r L + r^L * C ∧
    (0 < L → C * u^L < D * geom u r L + r^L * C) := by
  induction L with
  | zero => simp [geom]
  | succ L ih =>
    suffices h : C * u^(L+1) < D * geom u r (L+1) + r^(L+1) * C from
      ⟨Nat.le_of_lt h, fun _ => h⟩
    have step := Nat.mul_lt_mul_of_pos_right low (Nat.pow_pos (n := L) hu)
    have tail := Nat.mul_le_mul_left r ih.1
    rw [Nat.add_mul, Nat.mul_assoc r] at step
    rw [Nat.mul_add] at tail
    rw [geom, Nat.mul_add, Nat.pow_succ', Nat.pow_succ', ← Nat.mul_assoc C, ← Nat.mul_assoc D,
      Nat.mul_assoc r, Nat.mul_left_comm D r]
    omega

private def trial (u r D C L n : Nat) : Nat :=
  D * geom u r L * u^n + r^L * min (C*u^n) (D*geom u r n)

private theorem compare_trial {u : Nat} (hu : 0 < u) (r D C L n : Nat) :
    let fee := C * u^(L+n)
    let clipped := trial u r D C L n
    let raw := D * geom u r (L+n)
    min fee clipped = min fee raw ∧ (fee ≤ clipped ↔ fee ≤ raw) ∧
      (0 < L → (clipped ≤ fee ↔ raw ≤ fee)) := by
  dsimp only
  have full : D * geom u r (L+n) = D * geom u r L * u^n + r^L * (D * geom u r n) := by
    rw [geom_add, Nat.mul_add, Nat.mul_assoc D (geom u r L), Nat.mul_left_comm D (r^L)]
  unfold trial
  rw [full]
  by_cases h : D * geom u r n ≤ C * u^n
  · simp [Nat.min_eq_right h]
  · have cheap : C*u < D*u + r*C :=
      Nat.lt_of_not_ge (fun high => h (saturation u r D C n high))
    have bound := under hu r D C L cheap
    have le := Nat.mul_le_mul_right (u^n) bound.1
    have ord := Nat.mul_le_mul_left (r^L) (show C * u^n ≤ D * geom u r n by omega)
    rw [Nat.min_eq_left (by omega : C * u^n ≤ D * geom u r n), Nat.pow_add, ← Nat.mul_assoc C]
    rw [Nat.add_mul, Nat.mul_assoc (r^L)] at le
    refine ⟨by omega, by omega, ?_⟩
    intro hL
    have lt := Nat.mul_lt_mul_of_pos_right (bound.2 hL) (Nat.pow_pos (n := n) hu)
    rw [Nat.add_mul, Nat.mul_assoc (r^L)] at lt
    omega

/-- Constant report age d. The sign has one-slot correlation r/u, and
the latest observed timestamp advances by exactly L after an L-slot hold.
Here one slot of cost is Q*u^d units. A switch costing C/Q slots is
therefore charged C*u^d units at every review. -/
def block (u r d Q L : Nat) : Stage where
  base := Q * (L * u^(d+L) - r^d * geom u r L)
  gain := 2 * (Q * r^d) * geom u r L
  flip := u^L - r^L
  memory := 2 * r^L

variable {u r : Nat}

theorem block_weight (hr : r ≤ u) (d Q L : Nat) :
    (block u r d Q L).weight = 2 * u^L := by
  have := Nat.pow_le_pow_left hr L
  simp only [Stage.weight, Stage.stay, block]
  omega

/-- The two complementary expected miss counts sum to L slots. -/
theorem complementary (hr : r ≤ u) (d Q L : Nat) :
    2 * (block u r d Q L).base + (block u r d Q L).gain =
      (Q * u^d) * L * (block u r d Q L).weight := by
  have le : r^d * geom u r L ≤ L * u^(d+L) := by
    rw [Nat.pow_add, Nat.mul_left_comm L]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hr d) (geom_le hr L)
  rw [block_weight hr]
  simp only [block, Nat.mul_assoc]
  rw [← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel le, Nat.pow_add]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem calendar_mass (hr : r ≤ u) (d Q : Nat) (ls : List Nat) :
    mass (ls.map (block u r d Q)) = 2^ls.length * u^ls.sum := by
  induction ls with
  | nil => simp [mass]
  | cons L ls ih =>
    rw [List.map_cons, mass, block_weight hr, ih, List.sum_cons, List.length_cons,
      Nat.pow_succ, Nat.pow_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem mul_min (c a b : Nat) : c * min a b = min (c*a) (c*b) := by
  rcases Nat.le_total a b with le | le
  · rw [Nat.min_eq_left le, Nat.min_eq_left (Nat.mul_le_mul_left c le)]
  · rw [Nat.min_eq_right le, Nat.min_eq_right (Nat.mul_le_mul_left c le)]

private theorem actions (hr : r ≤ u) (d Q C L : Nat) (ls : List Nat)
    (ih : gap C (ls.map (block u r d Q)) =
        2^ls.length * min (C * u^ls.sum) (Q * r^d * geom u r ls.sum)) :
    C * mass (block u r d Q L :: ls.map (block u r d Q)) =
        2^(ls.length+1) * (C * u^(L+ls.sum)) ∧
    credit C (block u r d Q L) (ls.map (block u r d Q)) =
        2^(ls.length+1) * trial u r (Q * r^d) C L ls.sum := by
  constructor
  · rw [mass, block_weight hr, calendar_mass hr, Nat.pow_add u, Nat.pow_succ]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  · rw [credit, ih, calendar_mass hr, Nat.pow_succ, trial, Nat.mul_add _ (_ * _) (_ * _)]
    simp only [block, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- The gap, in the common scaled units, depends on the total remaining
duration and the mass. There is no requirement of equal hold times. -/
theorem calendar_gap (hu : 0 < u) (hr : r ≤ u) (d Q C : Nat) (ls : List Nat) :
    gap C (ls.map (block u r d Q)) =
      2^ls.length * min (C * u^ls.sum) (Q * r^d * geom u r ls.sum) := by
  induction ls with
  | nil => simp [gap, geom]
  | cons L ls ih =>
    have sides := actions hr d Q C L ls ih
    rw [List.map_cons, recursion, sides.1, sides.2, ← mul_min,
      (compare_trial hu r (Q * r^d) C L ls.sum).1, List.length_cons, List.sum_cons]

/-- On disagreement, switching is optimal exactly up to the sum of all
remaining predictive advantages at the initial age, including a tie. -/
theorem calendar_switch (hu : 0 < u) (hr : r ≤ u) (d Q C L : Nat) (ls : List Nat)
    (sign : Bool) :
    CanChoose (C * u^d) (block u r d Q L) (ls.map (block u r d Q)) (!sign) sign sign ↔
      C * u^(d+(L+ls.sum)) ≤ Q * r^d * geom u r (L+ls.sum) := by
  have sides := actions hr d Q (C*u^d) L ls (calendar_gap hu hr d Q (C*u^d) ls)
  rw [switch_iff, sides.1, sides.2, Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide : 0 < 2)),
      (compare_trial hu r (Q*r^d) (C*u^d) L ls.sum).2.1, Nat.mul_assoc C, ← Nat.pow_add]

/-- The reverse weak comparison holds for a positive first interval.
A zero-duration first interval would also permit costless postponement. -/
theorem calendar_stay (hu : 0 < u) (hr : r ≤ u) (d Q C L : Nat) (ls : List Nat)
    (sign : Bool) (hL : 0 < L) :
    CanChoose (C * u^d) (block u r d Q L) (ls.map (block u r d Q)) (!sign) sign (!sign) ↔
      Q * r^d * geom u r (L+ls.sum) ≤ C * u^(d+(L+ls.sum)) := by
  have sides := actions hr d Q (C*u^d) L ls (calendar_gap hu hr d Q (C*u^d) ls)
  rw [stay_iff, sides.1, sides.2, Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide : 0 < 2)),
      (compare_trial hu r (Q*r^d) (C*u^d) L ls.sum).2.2 hL, Nat.mul_assoc C, ← Nat.pow_add]

/-- A split or merge of review intervals preserves the first switching
test at the same age and remaining horizon. It need not preserve value. -/
theorem partition_invariance (hu : 0 < u) (hr : r ≤ u) (d Q C L M : Nat) (ls ms : List Nat)
    (sign : Bool) (same : L + ls.sum = M + ms.sum) :
    CanChoose (C*u^d) (block u r d Q L) (ls.map (block u r d Q)) (!sign) sign sign ↔
    CanChoose (C*u^d) (block u r d Q M) (ms.map (block u r d Q)) (!sign) sign sign := by
  rw [calendar_switch hu hr, calendar_switch hu hr, same]

/-- N further reviews of length L after the current one. -/
theorem periodic_switch (hu : 0 < u) (hr : r ≤ u) (d Q C L N : Nat) (sign : Bool) :
    CanChoose (C*u^d) (block u r d Q L) (List.replicate N (block u r d Q L))
      (!sign) sign sign ↔
    C * u^(d+L*(N+1)) ≤ Q * r^d * geom u r (L*(N+1)) := by
  have eq := calendar_switch hu hr d Q C L (List.replicate N L) sign
  rw [List.map_replicate, List.sum_replicate_nat, Nat.mul_comm N, Nat.add_comm L,
      ← Nat.mul_succ] at eq
  exact eq

/-- Strictly above saturation, no length or future calendar ever justifies
switching from a disagreeing installation. -/
theorem never_switch (hu : 0 < u) (hr : r ≤ u) (d Q C L : Nat) (ls : List Nat)
    (sign : Bool) (high : Q*r^d*u + r*(C*u^d) < C*u^d*u) :
    ¬ CanChoose (C*u^d) (block u r d Q L) (ls.map (block u r d Q)) (!sign) sign sign := by
  rw [calendar_switch hu hr, Nat.pow_add, ← Nat.mul_assoc C]
  exact Nat.not_le_of_lt (above_saturation hu r _ _ _ high)

theorem stay_forever (hu : 0 < u) (hr : r ≤ u) (d Q C L : Nat) (ls : List Nat)
    (sign : Bool) (hL : 0 < L) (high : Q*r^d*u + r*(C*u^d) ≤ C*u^d*u) :
    CanChoose (C*u^d) (block u r d Q L) (ls.map (block u r d Q)) (!sign) sign (!sign) := by
  rw [calendar_stay hu hr d Q C L ls sign hL, Nat.pow_add, ← Nat.mul_assoc C]
  exact saturation u r _ _ _ high

private theorem outgrow (lt : r < u) (k : Nat) : ∃ n : Nat, k * r^n < u^n := by
  have linear (n : Nat) : (r+n) * r^n ≤ r * u^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_succ, Nat.succ_mul, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc (r+n),
        ← Nat.mul_assoc r]
      have first := Nat.mul_le_mul_right r ih
      have last := Nat.mul_le_mul_left r (Nat.pow_le_pow_left (Nat.le_of_lt lt) n)
      have le := Nat.mul_le_mul_left (r * u^n) (show r+1 ≤ u by omega)
      rw [Nat.mul_succ] at le
      rw [Nat.mul_comm (r^n) r]
      exact Nat.le_trans (Nat.add_le_add first last) le
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst r
    exact ⟨1, by simp [lt]⟩
  · refine ⟨k*r, ?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    rw [← Nat.mul_assoc, Nat.mul_comm r k]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show k*r < r+k*r by omega)
      (Nat.pow_pos hr)) (linear _)

theorem frozen (u n : Nat) : geom u u n = n * u^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, ih, Nat.succ_mul n, Nat.add_comm, Nat.mul_left_comm u n, ← Nat.pow_succ']

/-- A charge below saturation is strictly beaten at a finite horizon,
including the frozen-sign case. -/
theorem below_saturation (hu : 0 < u) (hr : r ≤ u) (D C : Nat)
    (low : C*u < D*u + r*C) : ∃ n, C * u^n < D * geom u r n := by
  rcases Nat.eq_or_lt_of_le hr with same | lt
  · subst r
    rw [Nat.mul_comm u C] at low
    have pos := Nat.pos_of_mul_pos_right (show 0 < D*u by omega)
    have le := Nat.mul_le_mul_right C (show 1 ≤ D by omega)
    rw [Nat.one_mul] at le
    refine ⟨C+1, ?_⟩
    rw [frozen, ← Nat.mul_assoc D, Nat.mul_succ D]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hu)
  · obtain ⟨n, h⟩ := outgrow lt (D*u)
    have d : C*(u-r) + 1 ≤ D*u := by
      have le := Nat.mul_le_mul_right C hr
      rw [Nat.mul_comm u C] at le
      rw [Nat.mul_sub, Nat.mul_comm C r]
      omega
    have h' := Nat.mul_le_mul_right (u^n) d
    rw [Nat.add_mul, Nat.one_mul] at h'
    refine ⟨n, ?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a := u-r)
    rw [Nat.mul_left_comm (u-r) C, ← Nat.mul_assoc C, Nat.mul_left_comm (u-r) D,
      geom_closed, ← Nat.mul_assoc D, Nat.mul_sub (D*u)]
    omega

/-- Below the ceiling, there is a horizon beyond which disagreement
strictly forces a switch, uniformly over partitions of the remaining time. -/
theorem eventually_switch (hu : 0 < u) (hr : r ≤ u) (d Q C : Nat)
    (low : C*u^d*u < Q*r^d*u + r*(C*u^d)) :
    ∃ T, ∀ (L : Nat) (ls : List Nat) (sign : Bool), 0 < L → T ≤ L + ls.sum →
      ¬ CanChoose (C*u^d) (block u r d Q L) (ls.map (block u r d Q)) (!sign) sign (!sign) := by
  obtain ⟨T, lt⟩ := below_saturation hu hr _ _ low
  refine ⟨T, ?_⟩
  intro L ls sign hL long
  rw [calendar_stay hu hr d Q C L ls sign hL, Nat.not_le, Nat.pow_add, ← Nat.mul_assoc C,
      ← Nat.add_sub_of_le long, Nat.pow_add, geom_add, ← Nat.mul_assoc, Nat.mul_add,
      ← Nat.mul_assoc (Q * r^d)]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos hu)) (Nat.le_add_right _ _)

/-! ## Checks at a one-minute slot size -/

/-- Flip probability 1/10, fixed age two, switching cost one. A myopic
one-minute comparison stays. Both five-minute plans switch now. -/
theorem five_minutes (sign : Bool) :
    let x := block 5 4 2 1 1
    let y := block 5 4 2 1 5
    ¬ CanChoose 25 x [] (!sign) sign sign ∧
    ¬ CanChoose 25 x (List.replicate 4 x) (!sign) sign (!sign) ∧
    ¬ CanChoose 25 y [] (!sign) sign (!sign) := by
  dsimp only
  rw [switch_iff, stay_iff, stay_iff]
  decide

/-- Divide each value by its mass and by 25. More frequent reviews
can strictly improve expected cost while preserving the initial decision. -/
theorem frequency_value :
    let fine := List.replicate 5 (block 5 4 2 1 1)
    let coarse := [block 5 4 2 1 5]
    mass fine = 100000 ∧ value 25 fine false true = 5660000 ∧
    mass coarse = 6250 ∧ value 25 coarse false true = 378795 ∧
    value 25 fine false true * mass coarse < value 25 coarse false true * mass fine := by
  decide

/-- Flip probability 1/4, price 7/20, two one-slot reviews. The first
report has age two. A next report of age one advances the observed
timestamp by two. All costs are expressed in units of 1/80 of a slot. -/
theorem fresher_next (sign : Bool) :
    let x := block 2 1 2 20 1
    let y := block 2 1 1 40 1
    let faster : Stage := ⟨240, 160, 3, 2⟩
    ¬ CanChoose 28 x [x] (!sign) sign (!sign) ∧
    ¬ CanChoose 28 faster [y] (!sign) sign sign ∧
    credit 28 x [x] = 480 ∧ credit 28 faster [y] = 864 ∧
    mass [x,x] = 16 ∧ mass [faster,y] = 32 := by
  dsimp only
  rw [stay_iff, switch_iff]
  decide

end Review

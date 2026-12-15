import Std

/-!
# DETECT on binary ACK histories

An ACK is `true`. An alarm after a word of length i is dated i, including
the observation that triggered it. All probability calculations below are
integer identities with denominators explicitly cleared. The stopping-tree
bound is for finite deterministic trees.
-/

namespace Sea.TreeDetect

/-- First alarm in a finite observation window, or `none` if censored.
The supplied starting state may already be at the alarm. -/
def firstHit {α : Type} (step : α → Bool → α) (alarm : α → Bool)
    (z : α) (xs : List Bool) : Option Nat :=
  if alarm z then some 0
  else match xs with
    | [] => none
    | x :: rest => (firstHit step alarm (step z x) rest).map Nat.succ

/-- Only live pairs need to preserve the relation on the next bit. -/
theorem firstHit_eq {α β : Type}
    {f : α → Bool → α} {g : β → Bool → β}
    {a : α → Bool} {b : β → Bool} (R : α → β → Prop)
    (agree : ∀ u v, R u v → a u = b v)
    (next : ∀ u v x, R u v → a u = false → R (f u x) (g v x))
    {u : α} {v : β} (initial : R u v) (xs : List Bool) :
    firstHit f a u xs = firstHit g b v xs := by
  induction xs generalizing u v with
  | nil => rw [firstHit, firstHit, agree u v initial]
  | cons x xs ih =>
    rw [firstHit, firstHit, ← agree u v initial]
    cases ha : a u with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ih (next u v x initial ha)]

/-- Page's statistic in units of log 3. Natural subtraction reflects at zero. -/
def cusum (s : Nat) (x : Bool) : Nat := s + 1 - 2 * x.toNat

/-- Virtual work in half-packet units, with one half-packet admitted per turn. -/
def halfWork (q : Nat) (x : Bool) : Nat := if x then q - 1 else q + 1

theorem reflected_work (xs : List Bool) (q : Nat) :
    xs.foldl halfWork q = xs.foldl cusum q := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    have hx : halfWork q x = cusum q x := by
      cases x <;> simp [halfWork, cusum] <;> omega
    rw [hx]

/-- Fixed window 1 with gain 9, sample 10 for an ACK and 50 for a miss. -/
def estimator (e : Nat) (x : Bool) : Nat :=
  ((10 - 9) * e + 9 * (if x then 10 else 50)) / 10

def costAlarm (e : Nat) : Bool := decide (20 + 26 < e)
def levelTwo (s : Nat) : Bool := decide (2 ≤ s)

/-- The final pair records the triggering observation. -/
def matched (e s : Nat) : Prop :=
  (s = 0 ∧ (e = 10 ∨ e = 13)) ∨ (s = 1 ∧ e = 46) ∨ (s = 2 ∧ e = 49)

theorem matched_alarm (e s : Nat) (h : matched e s) :
    costAlarm e = levelTwo s := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem matched_next (e s : Nat) (x : Bool) (h : matched e s) (live : costAlarm e = false) :
    matched (estimator e x) (cusum s x) := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases x <;> simp [matched, estimator, cusum]
  · cases x <;> simp [matched, estimator, cusum]
  · cases x <;> simp [matched, estimator, cusum]
  · contradiction

/-- Equal dates of first switch on *every* finite input, even with censoring. -/
theorem estimator_matches (xs : List Bool) :
    firstHit estimator costAlarm 10 xs = firstHit cusum levelTwo 0 xs :=
  firstHit_eq matched matched_alarm matched_next (.inl ⟨rfl, .inl rfl⟩) xs

/-- Residual queue length and failed attempts on the packet at its head.
Admit one before each turn with capacity and retry cap both m+1. -/
def queueStep (m : Nat) (z : Nat × Nat) (x : Bool) : Nat × Nat :=
  let n := min (m + 1) (z.1 + 1)
  if x then (n - 1, 0)
  else if m + 1 ≤ z.2 + 1 then (n - 1, 0)
  else (n, z.2 + 1)

def countMiss (f : Nat) (x : Bool) : Nat := if x then f else f + 1

theorem countMiss_eq (xs : List Bool) (f : Nat) :
    xs.foldl countMiss f = f + xs.count false := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp [ih, countMiss, List.count_cons] <;> omega

/-- No capacity loss or retry drop occurs through the triggering turn. -/
theorem queue_matches_failures (m : Nat) (xs : List Bool) :
    firstHit (queueStep m) (fun z => decide (m ≤ z.1)) (0, 0) xs =
      firstHit countMiss (fun f => decide (m ≤ f)) 0 xs := by
  refine firstHit_eq (fun z f => z.1 = f ∧ z.2 ≤ f) ?_ ?_ ⟨rfl, Nat.le_refl _⟩ xs
  · intro z f h
    rw [h.1]
  · intro z f x h live
    simp only [decide_eq_false_iff_not] at live
    have room : z.1 + 1 ≤ m + 1 := by omega
    have budget : ¬ m + 1 ≤ z.2 + 1 := by omega
    cases x <;> simp [queueStep, countMiss, Nat.min_eq_right room, budget] <;> omega

/-- A two-turn witness separating packet backlog from virtual work. -/
theorem backlog_example :
    [false, true].foldl (queueStep 5) (0, 0) = (1, 0) ∧
    [false, true].foldl cusum 0 = 0 := by decide

/-! ## Level two, good ACK probability 3/4 and bad ACK probability 1/4 -/

/-- Good-link hitting time and nine times the bad-link hitting time. -/
def goodHit : Nat → Nat | 0 => 20 | 1 => 16 | _ => 0
def delay9 : Nat → Nat | 0 => 28 | 1 => 16 | _ => 0

theorem hitting_equations (s : Nat) (live : s < 2) :
    4 * goodHit s = 4 + 3 * goodHit (cusum s true) + goodHit (cusum s false) ∧
    4 * delay9 s = 36 + delay9 (cusum s true) + 3 * delay9 (cusum s false) := by
  have cases_s : s = 0 ∨ s = 1 := by omega
  rcases cases_s with rfl | rfl <;> decide

/-- The scaled two-state equations determine all four entries uniquely. -/
theorem hitting_unique (a₀ a₁ d₀ d₁ : Nat)
    (ha₀ : 4 * a₀ = 4 + 3 * a₀ + a₁) (ha₁ : 4 * a₁ = 4 + 3 * a₀)
    (hd₀ : 4 * d₀ = 36 + d₀ + 3 * d₁) (hd₁ : 4 * d₁ = 36 + d₀) :
    a₀ = goodHit 0 ∧ a₁ = goodHit 1 ∧ d₀ = delay9 0 ∧ d₁ = delay9 1 := by
  simp only [goodHit, delay9]
  omega

/-- Nonnegative version of the potential, credit(s) = -9 φ(s). -/
def credit : Nat → Nat | 0 => 152 | 1 => 96 | _ => 0

theorem credit_identity (s : Nat) :
    credit s + 3^s * delay9 s = 9 * goodHit s := by
  match s with
  | 0 | 1 => decide
  | _ + 2 => simp [credit, delay9, goodHit]

/-- Multiply the Bellman inequality by 36. The term 56 is 36 D b(0).
At s = 2 it is essential to include the live successor after an ACK. -/
theorem bellman (s : Nat) :
    36 + 3 * credit (cusum s true) + credit (cusum s false) +
      (if s = 0 then 56 else 0) ≤ 4 * credit s + 36 * 3^s := by
  match s with
  | 0 | 1 | 2 => decide
  | n + 3 =>
    have pos : 0 < 3^(n + 3) := Nat.pow_pos (by decide)
    have ha : cusum (n+3) true = n+2 := by simp [cusum] <;> omega
    have hf : cusum (n+3) false = n+4 := by simp [cusum]
    rw [ha, hf]
    simp only [credit, Nat.succ_ne_zero, ↓reduceIte]
    omega

/-! ## Finite stopping trees

Each child has one fewer available attempt. The two counts below are
expected exposed attempts times 4^n, where n is the remaining horizon.
Survival to a node fixes its observed prefix, so the bad-link count at
that node measures delay conditional on that history.
-/

inductive Plan : Nat → Type
  | stop {n : Nat} : Plan n
  | ask {n : Nat} (ack miss : Plan n) : Plan (n+1)

def goodNum : {n : Nat} → Plan n → Nat
  | _, .stop => 0
  | n+1, .ask a f => 4^(n+1) + 3 * goodNum a + goodNum f

def badNum : {n : Nat} → Plan n → Nat
  | _, .stop => 0
  | n+1, .ask a f => 4^(n+1) + badNum a + 3 * badNum f

/-- The bad-link mean is at most 28/9 at every live prefix. -/
def bounded : {n : Nat} → Plan n → Prop
  | _, .stop => True
  | n+1, .ask a f =>
      9 * badNum (.ask a f) ≤ 28 * 4^(n+1) ∧ bounded a ∧ bounded f

theorem delay_bound {n : Nat} {t : Plan n} (h : bounded t) :
    9 * badNum t ≤ 28 * 4^n := by
  cases t with
  | stop => simp [badNum]
  | ask _ _ => exact h.1

theorem join_bound (s m ga gf ba bf : Nat)
    (ack : 9 * ga ≤ credit (cusum s true) * m + 3^(cusum s true) * (9 * ba))
    (miss : 9 * gf ≤ credit (cusum s false) * m + 3^(cusum s false) * (9 * bf))
    (bound : 9 * ba ≤ 28 * m) :
    9 * (m * 4 + 3 * ga + gf) ≤
      credit s * (m * 4) + 3^s * (9 * (m * 4 + ba + 3 * bf)) := by
  have cert := Nat.mul_le_mul_right m (bellman s)
  cases s with
  | zero =>
    simp [cusum, credit] at ack miss ⊢
    omega
  | succ s =>
    have ha : cusum (s+1) true = s := by simp [cusum]
    have hf : cusum (s+1) false = s+2 := by simp [cusum]
    rw [Nat.mul_comm m 4]
    simp only [ha, hf, Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero, Nat.pow_succ,
      Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm (3^s) 3,
      Nat.mul_left_comm (3^s) 9, Nat.mul_left_comm (3^s) 4,
      Nat.mul_left_comm (credit (s+1)) 4] at ack miss cert ⊢
    omega

/-- Integrate the Bellman inequality over an arbitrary finite tree.
At zero the reflected likelihood needs the bad delay bound on the ACK
child. At positive states the likelihood is multiplicative on both edges. -/
theorem tree_bound {n : Nat} (t : Plan n) (h : bounded t) (s : Nat) :
    9 * goodNum t ≤ credit s * 4^n + 3^s * (9 * badNum t) := by
  induction t generalizing s with
  | stop => simp [goodNum]
  | @ask n a f iha ihf =>
    obtain ⟨_, ha, hf⟩ := h
    rw [goodNum, badNum, Nat.pow_succ]
    exact join_bound s (4^n) _ _ _ _
      (iha ha _) (ihf hf _) (delay_bound ha)

/-- Strict violation of the 28/9 delay bound at some live history. -/
def exceeds : {n : Nat} → Plan n → Prop
  | _, .stop => False
  | n+1, .ask a f =>
      28 * 4^(n+1) < 9 * badNum (.ask a f) ∨ exceeds a ∨ exceeds f

theorem bounded_of_no_excess {n : Nat} (t : Plan n) (h : ¬ exceeds t) :
    bounded t := by
  induction t with
  | stop => simp [bounded]
  | ask a f iha ihf =>
    exact ⟨Nat.le_of_not_gt (fun e => h (.inl e)),
      iha (fun e => h (.inr (.inl e))), ihf (fun e => h (.inr (.inr e)))⟩

/-- A finite tree cannot have mean 28/9 because its denominator divides 4^n. -/
theorem four_pow_mod_three (n : Nat) : ∃ k, 4^n = 3*k + 1 := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨4*k + 1, by rw [Nat.pow_succ, hk]; omega⟩

/-- With mean good-link run at least 20, every deterministic bounded-horizon
plan has a conditional bad-link mean strictly above 28/9 somewhere. -/
theorem finite_lower {n : Nat} (t : Plan n) (run : 20 * 4^n ≤ goodNum t) :
    exceeds t := by
  apply Classical.byContradiction
  intro h
  have b := bounded_of_no_excess t h
  have d := delay_bound b
  have sum := tree_bound t b 0
  simp only [credit, Nat.pow_zero, Nat.one_mul] at sum
  obtain ⟨k, hk⟩ := four_pow_mod_three n
  omega

/-! ## Arithmetic of matched good-link means for general levels -/

/-- Number of cumulative failures giving the same good-link mean as level h. -/
def matchedBacklog : Nat → Nat
  | 0 => 0
  | h+1 => 3 * matchedBacklog h + (h+1)

theorem matched_run (h : Nat) :
    4 * matchedBacklog h = 3 * (3^h - 1) - 2*h := by
  have identity : 4 * matchedBacklog h + 2*h + 3 = 3 * 3^h := by
    induction h with
    | zero => decide
    | succ h ih =>
      rw [matchedBacklog, Nat.pow_succ]
      omega
  omega

theorem backlog_growth (h : Nat) : h*h ≤ matchedBacklog h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have sq : h ≤ h*h := by
      cases h with
      | zero => decide
      | succ h => exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
    rw [matchedBacklog, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- The ratio m / ((3/4)(2h - 1 + 3⁻ʰ)) exceeds every natural C,
with the two stated good-link run lengths exactly equal. Denominators
are cleared by multiplying through by 4 * 3^h. -/
theorem ratio_unbounded (C : Nat) :
    ∃ h m : Nat, 0 < h ∧ 0 < m ∧ 4*m = 3 * (3^h - 1) - 2*h ∧
      3*C*((2*h-1)*3^h+1) < 4*m*3^h := by
  let h := 2*C+1
  have hp : 0 < h := Nat.zero_lt_succ _
  have pp : 0 < 3^h := Nat.pow_pos (by decide)
  have mp := Nat.lt_of_lt_of_le (Nat.mul_pos hp hp) (backlog_growth h)
  refine ⟨h, matchedBacklog h, hp, mp, matched_run h, ?_⟩
  have split : (2*h-1)*3^h + 3^h = 2*h*3^h := by
    have sub : 2*h - 1 + 1 = 2*h := by omega
    have eq := congrArg (fun x => x * 3^h) sub
    simpa only [Nat.add_mul, Nat.one_mul] using eq
  calc
    3*C*((2*h-1)*3^h+1) ≤ 3*C*(2*h*3^h) := Nat.mul_le_mul_left _ (by omega)
    _ = (3*C*2)*h*3^h := by simp only [Nat.mul_assoc]
    _ < (4*h)*h*3^h := Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right (by unfold h; omega) hp) pp
    _ = 4*(h*h)*3^h := by rw [Nat.mul_assoc 4 h h]
    _ ≤ 4*matchedBacklog h*3^h :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (backlog_growth h))

end Sea.TreeDetect

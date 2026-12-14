import Sea.Decision

/-!
# A cumulative cost bound for copy and redraw processes

One epoch changes a *joint* state of two systems on a shared mask. The
controller sees the first mask before choosing its first action. On each
later epoch it may use the full state, every earlier action and every earlier
mask. The new mask is sampled after this choice. The other system's rule
is part of the transition and cost functions.

All sums are unnormalized finite measures. For redraw law of mass W the
weight of one transition is Q = W (c + r). Divide a total for n + 1 epochs
by W Q^n when this is positive. Copying and drawing the same value afresh
both count.
-/

namespace Routing.Renewal

open Decision

variable {S A M Z : Type}

/-- The type S can be the subtype of states satisfying a joint invariant.
The first epoch may use a different initial condition and cost. -/
structure Process (S A M : Type) where
  law : Law M
  old : S → M
  step : S → A → M → S
  remote : S → A → M → Nat
  localCost : S → A → M → Nat
  start : A → M → S
  firstR : A → M → Nat
  firstG : A → M → Nat

/-- The mask stored for copying really is the last realized mask. -/
structure Faithful (P : Process S A M) : Prop where
  start : ∀ a m, P.old (P.start a m) = m
  step : ∀ s a m, P.old (P.step s a m) = m

/-- The copy comparison is pointwise. On redraw, compare the weighted
sums for **one** action over the whole law. The initialization bound instead
allows a separate choice for every first mask. -/
structure Certificate (P : Process S A M) (V : S → Nat) (δ I : Nat) : Prop where
  copy : ∀ s a, P.localCost s a (P.old s) + V (P.step s a (P.old s)) ≤
    P.remote s a (P.old s) + V s
  redraw : ∀ s a, P.law.total (fun m => P.localCost s a m + V (P.step s a m)) + δ ≤
    P.law.total (P.remote s a) + P.law.mass * V s
  initial : ∀ α : M → A, P.law.total (fun m => P.firstG (α m) m + V (P.start (α m) m)) ≤
    P.law.total (fun m => P.firstR (α m) m) + I

/-- Most recent pair first. A fixed seed, horizon and prior memory can all
be parameters of this function and of the first choice α. -/
abbrev Policy (S A M : Type) := S → List (A × M) → A

namespace Process

variable (P : Process S A M)

/-- The conditional integral of f given the previous mask x. -/
def branch (c r : Nat) (x : M) (f : M → Nat) : Nat :=
  c * P.law.mass * f x + r * P.law.total f

/-- Sum of epoch costs under a policy after initialization. Each current
cost is repeated once for every weighted continuation. -/
def tail (P : Process S A M) (c r : Nat) (π : Policy S A M) (d : S → A → M → Nat) :
    Nat → S → List (A × M) → Nat
  | 0, _, _ => 0
  | n+1, s, h =>
    let a := π s h
    P.branch c r (P.old s) (fun m =>
      (P.law.mass * (c+r))^n * d s a m +
      P.tail c r π d n (P.step s a m) ((a,m) :: h))

def total (c r n : Nat) (α : M → A) (π : Policy S A M)
    (d₀ : A → M → Nat) (d : S → A → M → Nat) : Nat :=
  P.law.total (fun m =>
    (P.law.mass * (c+r))^n * d₀ (α m) m +
    P.tail c r π d n (P.start (α m) m) [(α m,m)])

def totalR (c r n : Nat) (α : M → A) (π : Policy S A M) : Nat :=
  P.total c r n α π P.firstR P.remote

def totalG (c r n : Nat) (α : M → A) (π : Policy S A M) : Nat :=
  P.total c r n α π P.firstG P.localCost

theorem branch_const (c r : Nat) (x : M) (k : Nat) :
    P.branch c r x (fun _ => k) = P.law.mass * (c+r) * k := by
  simp only [branch, Law.total_const, Nat.add_mul, Nat.mul_add, Nat.mul_comm,
    Nat.mul_assoc, Nat.mul_left_comm]

theorem branch_add (c r : Nat) (x : M) (f g : M → Nat) :
    P.branch c r x (fun m => f m + g m) = P.branch c r x f + P.branch c r x g := by
  simp only [branch, Law.total_add, Nat.mul_add]
  omega

theorem branch_scale (c r : Nat) (x : M) (k : Nat) (f : M → Nat) :
    P.branch c r x (fun m => k * f m) = k * P.branch c r x f := by
  simp only [branch, ← Law.scale, Nat.mul_add, Nat.mul_comm, Nat.mul_assoc,
    Nat.mul_left_comm]

theorem branch_le (c r : Nat) (x : M) {f g : M → Nat} (h : ∀ m, f m ≤ g m) :
    P.branch c r x f ≤ P.branch c r x g :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (h x))
    (Nat.mul_le_mul_left _ (P.law.total_le fun m _ => h m))

end Process

namespace Certificate

variable {P : Process S A M} {V : S → Nat} {δ I : Nat}
  (K : Certificate P V δ I)

include K

/-- Combining the two branches costs no worst-case charge on the copies.
Redraws earn the full expected surplus, even when their value repeats. -/
theorem one (c r : Nat) (s : S) (a : A) :
    P.branch c r (P.old s) (P.localCost s a) +
      P.branch c r (P.old s) (fun m => V (P.step s a m)) + r * δ ≤
    P.branch c r (P.old s) (P.remote s a) + P.law.mass * (c+r) * V s := by
  rw [← Process.branch_add]
  have h := Nat.add_le_add (Nat.mul_le_mul_left (c * P.law.mass) (K.copy s a))
    (Nat.mul_le_mul_left r (K.redraw s a))
  simp only [Process.branch, Nat.add_mul, Nat.mul_add, Nat.mul_comm,
    Nat.mul_assoc, Nat.mul_left_comm] at h ⊢
  omega

omit K in
/-- Cancel the expected potential at a boundary. The current epoch is
repeated k times, once for each continuation with its weight. -/
theorem joinCosts {k g v b t i G p B : Nat}
    (now : g + v + t ≤ b + i) (later : G + p ≤ B + k * v) :
    k * g + G + (p + k * t) ≤ k * b + B + k * i := by
  have h := Nat.mul_le_mul_left k now
  simp only [Nat.mul_add] at h
  omega

omit K in
private theorem shift (q n t : Nat) :
    q * (n * t * q^(n-1)) = n * t * q^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, Nat.pow_succ]
    ac_rfl

/-- The comparison from any joint state, including any carried queues and
installed routes. For n ≥ 1 the credit n r δ is multiplied by Q^(n-1), so
the corresponding expected credit is n r δ / Q. At n = 0 it vanishes. -/
theorem tail_bound (c r n : Nat) (π : Policy S A M) (s : S) (h : List (A × M)) :
    P.tail c r π P.localCost n s h +
      n * (r * δ) * (P.law.mass * (c+r))^(n-1) ≤
    P.tail c r π P.remote n s h + (P.law.mass * (c+r))^n * V s := by
  induction n generalizing s h with
  | zero => simp [Process.tail]
  | succ n ih =>
    have later := P.branch_le c r (P.old s) (fun m =>
      ih (P.step s (π s h) m) ((π s h,m) :: h))
    rw [Process.branch_add, Process.branch_const, shift, Process.branch_add,
      Process.branch_scale] at later
    have joined := joinCosts (K.one c r s (π s h)) later
    rw [Process.tail, Process.tail, Process.branch_add, Process.branch_add,
      Process.branch_scale, Process.branch_scale, Nat.succ_sub_one, Nat.pow_succ,
      Nat.succ_mul, Nat.add_mul]
    rw [Nat.mul_comm (r * δ) ((P.law.mass * (c+r))^n),
      Nat.mul_assoc _ (P.law.mass * (c+r)) (V s)]
    exact joined

/-- One initial action after seeing the mask, followed by n adaptive
choices before seeing each innovation. When W and c+r are positive the
expected remote cost minus the expected local cost is at least
(n r δ / (c+r) - I) / W. -/
theorem bound (c r n : Nat) (α : M → A) (π : Policy S A M) :
    P.totalG c r n α π * (c+r) + n*r*δ * (P.law.mass * (c+r))^n ≤
    P.totalR c r n α π * (c+r) + I*(c+r) * (P.law.mass * (c+r))^n := by
  have init := K.initial α
  rw [Law.total_add] at init
  have later := P.law.total_le (fun m _ =>
    K.tail_bound c r n π (P.start (α m) m) [(α m,m)])
  rw [Law.total_add, Law.total_const, Law.total_add, ← Law.scale] at later
  have both := joinCosts (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) init) later
  rw [Nat.mul_zero, Nat.add_zero] at both
  have scaled := Nat.mul_le_mul_right (c+r) both
  rw [Nat.add_mul, Nat.add_mul _ (_ * I) (c+r)] at scaled
  unfold Process.totalG Process.totalR Process.total
  rw [Law.total_add, ← Law.scale, Law.total_add, ← Law.scale]
  rw [Nat.mul_comm (P.law.mass * _) (c+r), ← Nat.mul_assoc (c+r) P.law.mass,
    Nat.mul_comm (c+r) P.law.mass, shift] at scaled
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using scaled

/-- The same strict threshold works simultaneously for every policy. -/
theorem strict (c r n : Nat) (α : M → A) (π : Policy S A M)
    (hW : 0 < P.law.mass) (h : (c+r)*I < n*r*δ) :
    P.totalG c r n α π < P.totalR c r n α π := by
  have pos : 0 < c+r := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr] at h
    · exact Nat.add_pos_right _ hr
  have hq : 0 < (P.law.mass * (c+r))^n := Nat.pow_pos (Nat.mul_pos hW pos)
  rw [Nat.mul_comm (c+r) I] at h
  have gain := Nat.mul_lt_mul_of_pos_right h hq
  have cost := K.bound c r n α π
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_right
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left gain _) cost))

end Certificate

/-! ## Common mask histories and deterministic execution -/

namespace Process

variable (P : Process S A M)

/-- Integrate an observable of n subsequent masks in chronological order.
Only the mask law and the most recent mask enter these weights. -/
def tree (P : Process S A M) (c r : Nat) : Nat → M → (List M → Nat) → Nat
  | 0, _, f => f []
  | n+1, x, f => P.branch c r x (fun m => P.tree c r n m (fun ms => f (m :: ms)))

def traces (c r n : Nat) (f : M → List M → Nat) : Nat :=
  P.law.total (fun m => P.tree c r n m (f m))

theorem tree_const (c r n : Nat) (m : M) (k : Nat) :
    P.tree c r n m (fun _ => k) = (P.law.mass * (c+r))^n * k := by
  induction n generalizing m with
  | zero => simp [tree]
  | succ n ih =>
    simp only [tree, ih, branch_const, Nat.pow_succ]
    ac_rfl

theorem traces_mass (c r n : Nat) :
    P.traces c r n (fun _ _ => 1) = P.law.mass * (P.law.mass * (c+r))^n := by
  simp only [traces, tree_const, Nat.mul_one, Law.total_const]

theorem tree_add (c r n : Nat) (m : M) (f g : List M → Nat) :
    P.tree c r n m (fun ms => f ms + g ms) = P.tree c r n m f + P.tree c r n m g := by
  induction n generalizing m f g with
  | zero => rfl
  | succ n ih =>
    simp only [tree]
    rw [← branch_add]
    apply congrArg (P.branch c r m)
    funext x
    exact ih x (fun ms => f (x :: ms)) (fun ms => g (x :: ms))

/-- Execute the realized masks. The action is fixed before the head of the
remaining list is supplied to the transition. -/
def play (P : Process S A M) (π : Policy S A M) : S → List (A × M) → List M → S
  | s, _, [] => s
  | s, h, m :: ms =>
    let a := π s h
    P.play π (P.step s a m) ((a,m) :: h) ms

def finish (α : M → A) (π : Policy S A M) (m : M) (ms : List M) : S :=
  P.play π (P.start (α m) m) [(α m,m)] ms

def playCost (P : Process S A M) (π : Policy S A M) (d : S → A → M → Nat) :
    S → List (A × M) → List M → Nat
  | _, _, [] => 0
  | s, h, m :: ms =>
    let a := π s h
    d s a m + P.playCost π d (P.step s a m) ((a,m) :: h) ms

def cost (α : M → A) (π : Policy S A M) (d₀ : A → M → Nat) (d : S → A → M → Nat)
    (m : M) (ms : List M) : Nat :=
  d₀ (α m) m + P.playCost π d (P.start (α m) m) [(α m,m)] ms

/-- Match the costs to a cumulative counter on every path. -/
theorem play_stat (π : Policy S A M) (d : S → A → M → Nat) (U : S → Nat)
    (hstep : ∀ s a m, U (P.step s a m) = U s + d s a m)
    (s : S) (h : List (A × M)) (ms : List M) :
    U (P.play π s h ms) = U s + P.playCost π d s h ms := by
  induction ms generalizing s h with
  | nil => rfl
  | cons m ms ih =>
    simp only [play, playCost, ih, hstep, Nat.add_assoc]

theorem finish_stat (α : M → A) (π : Policy S A M) (d₀ : A → M → Nat)
    (d : S → A → M → Nat) (U : S → Nat)
    (hstart : ∀ a m, U (P.start a m) = d₀ a m)
    (hstep : ∀ s a m, U (P.step s a m) = U s + d s a m)
    (m : M) (ms : List M) :
    U (P.finish α π m ms) = P.cost α π d₀ d m ms := by
  rw [finish, P.play_stat π d U hstep, hstart, cost]

end Process

namespace Faithful

variable {P : Process S A M} (F : Faithful P)

include F

theorem tail_paths (c r n : Nat) (π : Policy S A M) (d : S → A → M → Nat)
    (s : S) (h : List (A × M)) :
    P.tail c r π d n s h = P.tree c r n (P.old s) (P.playCost π d s h) := by
  induction n generalizing s h with
  | zero => rfl
  | succ n ih =>
    rw [Process.tail, Process.tree]
    apply congrArg (P.branch c r (P.old s))
    funext m
    simp only [Process.playCost]
    rw [P.tree_add c r n m (fun _ => d s (π s h) m)
      (P.playCost π d (P.step s (π s h) m) ((π s h,m) :: h))]
    rw [Process.tree_const, ih, F.step]

/-- Both systems' sums use the same measure on mask sequences. -/
theorem total_paths (c r n : Nat) (α : M → A) (π : Policy S A M) (d₀ : A → M → Nat)
    (d : S → A → M → Nat) :
    P.total c r n α π d₀ d = P.traces c r n (P.cost α π d₀ d) := by
  unfold Process.total Process.traces
  apply congrArg P.law.total
  funext m
  unfold Process.cost
  rw [P.tree_add c r n m (fun _ => d₀ (α m) m)
    (P.playCost π d (P.start (α m) m) [(α m,m)])]
  rw [Process.tree_const, F.tail_paths, F.start]

/-- A physical cumulative counter gives the same weighted total as the
sum of the one-epoch charges in the certificate. -/
theorem total_stat (c r n : Nat) (α : M → A) (π : Policy S A M) (d₀ : A → M → Nat)
    (d : S → A → M → Nat) (U : S → Nat)
    (hstart : ∀ a m, U (P.start a m) = d₀ a m)
    (hstep : ∀ s a m, U (P.step s a m) = U s + d s a m) :
    P.total c r n α π d₀ d = P.traces c r n (fun m ms => U (P.finish α π m ms)) := by
  rw [F.total_paths]
  apply congrArg (P.traces c r n)
  funext m ms
  exact (P.finish_stat α π d₀ d U hstart hstep m ms).symm

end Faithful

namespace Certificate

variable {P : Process S A M} {V : S → Nat} {δ I : Nat} (K : Certificate P V δ I)

include K

/-- Choose a whole adaptive controller using any independent finite seed
law. The seed may include arbitrary prehistory independent of the mask
sequence. Both the first choice and every later response may use it. -/
theorem mixture (c r n : Nat) (μ : Law Z) (α : Z → M → A) (π : Z → Policy S A M) :
    μ.total (fun z => P.totalG c r n (α z) (π z)) * (c+r) +
      μ.mass * (n*r*δ * (P.law.mass * (c+r))^n) ≤
    μ.total (fun z => P.totalR c r n (α z) (π z)) * (c+r) +
      μ.mass * (I*(c+r) * (P.law.mass * (c+r))^n) := by
  have scale (f : Z → Nat) : μ.total (fun z => f z * (c+r)) = μ.total f * (c+r) := by
    simp only [Nat.mul_comm _ (c+r), ← Law.scale]
  have h := μ.total_le (fun z _ => K.bound c r n (α z) (π z))
  rw [Law.total_add, Law.total_const, Law.total_add, Law.total_const,
    scale, scale] at h
  exact h

theorem mixture_strict (c r n : Nat) (μ : Law Z) (α : Z → M → A) (π : Z → Policy S A M)
    (hμ : 0 < μ.mass) (hW : 0 < P.law.mass) (h : (c+r)*I < n*r*δ) :
    μ.total (fun z => P.totalG c r n (α z) (π z)) <
    μ.total (fun z => P.totalR c r n (α z) (π z)) := by
  have hh : μ.total (fun z => P.totalG c r n (α z) (π z) + 1) ≤
      μ.total (fun z => P.totalR c r n (α z) (π z)) :=
    μ.total_le (fun z _ => K.strict c r n (α z) (π z) hW h)
  rw [Law.total_add, Law.total_const, Nat.mul_one] at hh
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hμ) hh

end Certificate

end Routing.Renewal

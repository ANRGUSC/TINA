import Std

/-!
# Observing a common redraw through reserved labels

U and D are the positive integer weights of a working and a blocked exit.
With k observed labels, W = (U+D)^k and A = max(U,D)^k. All expectations
in a finite comparison can be multiplied by a common positive integer.
-/
namespace Routing.MultiAlarm

/-- Exact weight of one word of observed bits. -/
def atom (U D : Nat) : List Bool → Nat
  | [] => 1
  | b :: bs => (if b then U else D) * atom U D bs

/-- Unnormalized expectation over independent bits. -/
def cube (U D : Nat) : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | n+1, f => U * cube U D n (fun bs => f (true :: bs)) +
      D * cube U D n (fun bs => f (false :: bs))

theorem heaviest (U D : Nat) (old : List Bool) :
    atom U D old ≤ (max U D)^old.length := by
  induction old with
  | nil => simp [atom]
  | cons b bs ih =>
    rw [atom, List.length_cons, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul ih (by split <;> omega)

theorem constant (U D n x : Nat) :
    cube U D n (fun _ => x) = (U+D)^n*x := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    rw [cube, ih, ← Nat.add_mul, Nat.pow_succ]
    ac_rfl

/-- Separate the unchanged word from every different word. -/
theorem separate (U D : Nat) (old : List Bool) (x y : Nat) :
    cube U D old.length (fun bs => if bs = old then x else y) + atom U D old*y =
      atom U D old*x + (U+D)^old.length*y := by
  induction old with
  | nil => simp [cube, atom]
  | cons b bs ih =>
    cases b
    · have e := congrArg (fun z => D*z) ih
      simp [cube, atom, constant, Nat.pow_succ]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] at e ⊢
      omega
    · have e := congrArg (fun z => U*z) ih
      simp [cube, atom, constant, Nat.pow_succ]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] at e ⊢
      omega

/-- An unchanged word gives silence. On a change, use W-A alarm tickets
and A-m silence tickets out of W-m, where m is the old word's weight.
The two payoffs may be arbitrary, with outside bits held fixed. -/
theorem thinning {U D : Nat} (u : 0 < U) (d : 0 < D)
    (old : List Bool) (k : 0 < old.length) :
    let W := (U+D)^old.length
    let A := (max U D)^old.length
    let m := atom U D old
    0 < W-m ∧ (W-A) + (A-m) = W-m ∧
    ∀ silent alarm : Nat,
      cube U D old.length (fun bs => if bs = old then (W-m)*silent
        else (A-m)*silent + (W-A)*alarm) = (W-m)*(A*silent + (W-A)*alarm) := by
  let W := (U+D)^old.length
  let A := (max U D)^old.length
  let m := atom U D old
  have ma : m ≤ A := heaviest U D old
  have aw : A < W := Nat.pow_lt_pow_left (by omega) (by omega)
  refine ⟨by omega, by omega, ?_⟩
  intro silent alarm
  let y := (A-m)*silent + (W-A)*alarm
  have h := separate U D old ((W-m)*silent) y
  have split : W = m + (W-m) := by omega
  change _ + m*y = m*((W-m)*silent) + W*y at h
  rw [show W*y = m*y + (W-m)*y by rw [← Nat.add_mul, ← split]] at h
  have s : m*silent + y = A*silent + (W-A)*alarm := by
    unfold y
    rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le ma]
  calc
    _ = (W-m)*(m*silent + y) := by
      rw [Nat.mul_add, Nat.mul_left_comm _ m]
      rw [Nat.add_comm (m*y) ((W-m)*y), ← Nat.add_assoc] at h
      exact Nat.add_right_cancel h
    _ = _ := by rw [s]

/-- One redraw can introduce B new discrepancies on a miss. Previously
charged labels still count only if their exits fail on the new mask. -/
theorem entry {W A U D B before kept added after : Nat}
    (survive : (U+D)*kept ≤ D*before)
    (miss : W*added ≤ A*B) (union : after ≤ kept+added) :
    W*(U+D)*after ≤ W*D*before + A*(U+D)*B := by
  have h := Nat.mul_le_mul_left W survive
  have i := Nat.mul_le_mul_left (U+D) miss
  have j := Nat.mul_le_mul_left (W*(U+D)) union
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] at h i j ⊢
  omega

/-- Divide the conclusion by W*U to get the uniform Bδ/s allowance.
The initial mask is treated as observed. -/
theorem survival {W A U D B n : Nat} {x : Nat → Nat}
    (u : 0 < U) (start : x 0 = 0)
    (step : ∀ i, i < n → W*(U+D)*x (i+1) ≤ W*D*x i + A*(U+D)*B) :
    W*U*x n ≤ A*(U+D)*B := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have h := Nat.mul_le_mul_left D (ih fun i hi => step i (by omega))
    have i := Nat.mul_le_mul_left U (step n (by omega))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < U+D by omega)
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] at h i ⊢
    omega

def total (w x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total w x n + w n*x n

/-- Weight draw intervals by any fixed durations, including a truncated
last interval. Conditional on the redraw dates these weights are fixed. -/
theorem average {W A U D B n : Nat} {x : Nat → Nat} (w : Nat → Nat)
    (u : 0 < U) (start : x 0 = 0)
    (step : ∀ i, i+1 < n → W*(U+D)*x (i+1) ≤ W*D*x i + A*(U+D)*B) :
    W*U*total w x n ≤ A*(U+D)*B*total w (fun _ => 1) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have prior := fun i (hi : i < n) => step i (by omega)
    have h := ih fun i hi => step i (by omega)
    have j := Nat.mul_le_mul_left (w n) (survival u start prior)
    simp only [total, Nat.mul_add, Nat.mul_one, Nat.mul_comm, Nat.mul_assoc,
      Nat.mul_left_comm] at h j ⊢
    omega

/-- Uppercase Y,F denote the comparison policy. K bounds the loss
from reserving monitors. Set K to zero for separate observers.
With B=M and price L/R, the support gap is at most
(L/R+1)K + (L/R+1/s)Mδ. -/
theorem support {W A U D M B K Y F y f x : Nat} (L R : Nat)
    (lost : W*Y ≤ W*(y+K) + A*M)
    (extra : f ≤ F+K+x) (tail : W*U*x ≤ A*(U+D)*B) :
    W*U*(L*Y+R*f) ≤ W*U*(L*y+R*F+(L+R)*K) + A*(L*U*M+R*(U+D)*B) := by
  have h := Nat.mul_le_mul_left (U*L) lost
  have i := Nat.mul_le_mul_left (W*U*R) extra
  have j := Nat.mul_le_mul_left R tail
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] at h i j ⊢
  omega

/-- A ratio comparison after clearing both delivery denominators.
On each side the ledger counts terminal recovery. -/
theorem price {W A U D M B K Y F T y f t x : Nat}
    (lost : W*Y ≤ W*(y+K) + A*M)
    (extra : f ≤ F+K+x) (tail : W*U*x ≤ A*(U+D)*B)
    (virtual : T = 2*Y+F) (actual : t = 2*y+f) :
    W*U*(Y*t) ≤ W*U*(y*T+(F+Y)*K) + A*(F*U*M+Y*(U+D)*B) := by
  have h := support F Y lost extra tail
  rw [virtual, actual]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] at h ⊢
  omega

/-- Bernoulli's inequality with positive denominators cleared. -/
theorem bernoulli (a c h : Nat) :
    (a+h*c)*a^h ≤ a*(a+c)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have add : (a+(h+1)*c)*a ≤ (a+h*c)*(a+c) := by
      have nonneg := Nat.zero_le (h*c*c)
      rw [Nat.succ_mul]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] at nonneg ⊢
      omega
    calc
      _ = ((a+(h+1)*c)*a)*a^h := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((a+h*c)*(a+c))*a^h := Nat.mul_le_mul_right _ add
      _ = ((a+h*c)*a^h)*(a+c) := by ac_rfl
      _ ≤ a*(a+c)^h*(a+c) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- A block of h labels reduces the miss probability to at most one half. -/
theorem halve {U D h : Nat} (u : 0 < U) (size : max U D ≤ h*min U D) :
    2*(max U D)^h ≤ (U+D)^h := by
  let a := max U D
  let c := min U D
  have w : a+c = U+D := by unfold a c; omega
  have pos : 0 < a := by unfold a; omega
  have s : a ≤ h*c := size
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← w]
  calc
    _ = (a+a)*a^h := by rw [Nat.add_mul, Nat.mul_left_comm a 2, Nat.two_mul]
    _ ≤ (a+h*c)*a^h := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := bernoulli a c h

/-- At k = h(floor(log₂ M)+1), the rank times the miss probability
is at most one. Reserving k labels also requires that they fit. -/
theorem threshold {U D h M : Nat} (u : 0 < U) (size : max U D ≤ h*min U D)
    (m : 0 < M) :
    let k := h*(M.log2+1)
    M*(max U D)^k ≤ (U+D)^k := by
  have small : M < 2^(M.log2+1) := (Nat.log2_lt (by omega)).mp (by omega)
  have bound := Nat.pow_le_pow_left (halve u size) (M.log2+1)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at bound
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt small)) bound

/-- For fair bits, the prescribed number fits in every positive rank. -/
theorem fair {M : Nat} (m : 0 < M) :
    M.log2+1 ≤ M ∧ M < 2^(M.log2+1) := by
  have s : M.log2 < M := (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
  exact ⟨s, (Nat.log2_lt (by omega)).mp (by omega)⟩

/-- With Mδ ≤ 1, the term outside the monitor charge is bounded
independently of rank. C is the common scale used for expectations. -/
theorem bounded {W A U D M K Y F y f x C : Nat} (L R : Nat)
    (pos : 0 < W) (small : M*A ≤ W)
    (lost : W*Y ≤ W*(y+K) + A*(M*C))
    (extra : f ≤ F+K+x) (tail : W*U*x ≤ A*(U+D)*(M*C)) :
    U*(L*Y+R*f) ≤ U*(L*y+R*F+(L+R)*K) + (L*U+R*(U+D))*C := by
  have gap := support L R lost extra tail
  have pay := Nat.mul_le_mul_right ((L*U+R*(U+D))*C) small
  apply Nat.le_of_mul_le_mul_left _ pos
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] at gap pay ⊢
  omega

end Routing.MultiAlarm

import Sea.Three

/-!
# Occupancy and retries under a held command

The first checks use the actual three-slot updates. Fresh masks thin
the exposed set. The last bound sums the induced deficit recurrence
on an arbitrary finite horizon after clearing denominators.
-/

namespace Routing.HeldRate

open Epoch Three

def cost (d k : Nat) := 3*k + 2*d + if k = 1 then d else 0
def dead (x : M) := if pop x = 0 then 1 else 0
def added (q : M) (i : A) (x : M) := (!q i && !x i).toNat
def retry (q : M) (i : A) (z : M) := if pop z = 0 then 0 else (q i).toNat

theorem slope (d k l : Nat) (hd : d ≤ 1) (hk : d ≤ k) :
    cost d l + 2*(k-l) ≤ cost d k + 3*(l-k) := by
  unfold cost
  split <;> split <;> omega

/-- A copy uses the preceding mask, so an occupied target on a live
mask certainly rejects at least twice. -/
def CopyOK (q : M) (j i : A) (x : M) : Prop :=
  let u := epoch 3 {old := j, q := q} ⟨i,x⟩
  (∀ b, q b = true → x b = false) →
  q j = !x j →
  pop u.q = pop q + added q i x ∧
  cost (dead x) (pop u.q) + 2*retry q i x ≤ u.rejected + u.failed + 2*added q i x ∧
  3*dead x + 3*retry q i x ≤ u.loss + added q i x

instance (q : M) (j i : A) (x : M) : Decidable (CopyOK q j i x) := by
  unfold CopyOK
  infer_instance

set_option maxHeartbeats 4800000 in
private theorem copies : ∀ a b c d e f : Bool, ∀ j i : A,
    CopyOK (bits a b c) j i (bits d e f) := by decide

theorem copy (q : M) (j i : A) (x : M)
    (clear : ∀ b, q b = true → x b = false) (old : q j = !x j) :
    let u := block 3 {old := j, q := q} ⟨i,x⟩
    pop u.q = pop q + added q i x ∧
    cost (dead x) (pop u.q) + 2*retry q i x ≤ u.rejected + u.failed + 2*added q i x ∧
    3*dead x + 3*retry q i x ≤ u.loss + added q i x := by
  have h := copies (q 0) (q 1) (q 2) (x 0) (x 1) (x 2) j i
  rw [eta, eta] at h
  rw [block_eq_epoch (by decide)]
  exact h clear old

def FreshOK (q : M) (j i : A) (x : M) : Prop :=
  let u := epoch 3 {old := j, q := q} ⟨i,x⟩
  added q i x ≤ pop u.q ∧
  cost (dead x) (pop u.q) + 2*(q i).toNat ≤ u.rejected + u.failed + 2*added q i x + 3 ∧
  3*dead x + 3*(q i).toNat ≤ u.loss + added q i x + 3

instance (q : M) (j i : A) (x : M) : Decidable (FreshOK q j i x) := by
  unfold FreshOK
  infer_instance

set_option maxHeartbeats 4800000 in
private theorem freshCheck : ∀ a b c d e f : Bool, ∀ j i : A,
    FreshOK (bits a b c) j i (bits d e f) := by decide

theorem fresh (q : M) (j i : A) (x : M) :
    let u := block 3 {old := j, q := q} ⟨i,x⟩
    added q i x ≤ pop u.q ∧
    cost (dead x) (pop u.q) + 2*(q i).toNat ≤ u.rejected + u.failed + 2*added q i x + 3 ∧
    3*dead x + 3*(q i).toNat ≤ u.loss + added q i x + 3 := by
  have h := freshCheck (q 0) (q 1) (q 2) (x 0) (x 1) (x 2) j i
  rw [eta, eta] at h
  rw [block_eq_epoch (by decide)]
  exact h

def kept (k : Nat) (x : M) := pop (fun j : A => decide (j.val < k) && !x j)

/-- Counts of blocked exposed lanes by redraw, including the dead indicator. -/
def count (q : M) (i : A) (k d : Nat) :=
  law.total (fun x => if pop (residue q i x) = k ∧ dead x = d then 1 else 0)

def canon (b k d : Nat) :=
  law.total (fun x => if kept b x = k ∧ dead x = d then 1 else 0)

set_option maxHeartbeats 4800000 in
private theorem countCheck : ∀ a b c : Bool, ∀ i : A, ∀ k : Fin 4, ∀ d : Fin 2,
    let q := bits a b c
    count q i k d = canon (pop (fill q i)) k d := by decide

theorem relabel (q : M) (i : A) (k : Fin 4) (d : Fin 2) :
    count q i k d = canon (pop (fill q i)) k d := by
  have h := countCheck (q 0) (q 1) (q 2) i k d
  rw [eta] at h
  exact h

def row (b : Nat) := [1,2,3].map fun l =>
  law.total (fun x => if kept b x + 1 - dead x = l then 1 else 0)

theorem rows : [1,2,3].map row = [[17,15,0],[6,21,5],[1,15,16]] := by decide

private theorem shrinkCheck : ∀ k l : Fin 4,
    law.total (fun x => kept k x - kept l x) = 16*(k.val-l.val) := by decide

theorem shrink (k l : Nat) (hk : k ≤ 3) (hl : l ≤ 3) :
    law.total (fun x => kept k x - kept l x) = 16*(k-l) :=
  shrinkCheck ⟨k,by omega⟩ ⟨l,by omega⟩

/-- The copy component cannot increase the deficit. For the fresh
component this bound uses the same canonical mask in both counts. -/
theorem deficit (q : M) (j i : A) (z : M) (l p r : Nat)
    (clear : ∀ b, q b = true → z b = false) (old : q j = !z j)
    (size : l + 1 - dead z ≤ 3) :
    32*p*(l - pop (block 3 {old := j,q := q} ⟨i,z⟩).q) +
    r*law.total (fun x => kept (l+1-dead z) x - kept (pop (fill q i)) x) ≤
    16*((2*p+r)*(l-pop q) + r*retry q i z) := by
  rw [(copy q j i z clear old).1, shrink _ _ size (pop_le _)]
  have h := pop_fill q i
  have t := Bool.toNat_le (q i)
  have hh : l + 1 - dead z - pop (fill q i) ≤ (l - pop q) + retry q i z := by
    unfold dead retry
    split <;> omega
  have l₁ := Nat.mul_le_mul_left (32*p) (show l - (pop q + added q i z) ≤ l - pop q by omega)
  have l₂ := Nat.mul_le_mul_left (r*16) hh
  rw [show (32 : Nat) = 2*16 by decide] at l₁ ⊢
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at l₁ l₂ ⊢
  omega


def geom (p q : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => q^n + p*geom p q n

private theorem geom_id (p r n : Nat) :
    r*geom p (p+r) n + p^n = (p+r)^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, Nat.pow_succ, Nat.pow_succ]
    have e := congrArg (fun a => p*a) ih
    dsimp only at e
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at e ⊢
    omega

def wt (p r n t : Nat) := (p+r)^t * geom p (p+r) (n-t)

private theorem weight (p r n t : Nat) (ht : t < n) :
    wt p r n t * (p+r) = (p+r)^n + p * wt p r n (t+1) ∧
    wt p r n t * r ≤ (p+r)^n - p^n := by
  have h : (p+r)^(t+1) * (p+r)^(n-(t+1)) = (p+r)^n := by
    rw [← Nat.pow_add, Nat.add_sub_of_le ht]
  constructor
  · unfold wt
    rw [show n-t = n-(t+1)+1 by omega, geom, ← h, Nat.pow_succ]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  · have h' := congrArg (fun a => (p+r)^t*a) (geom_id p r (n-t))
    dsimp only at h'
    rw [Nat.mul_add, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt ht)] at h'
    have b := Nat.mul_le_mul_right (p^(n-t))
      (Nat.pow_le_pow_left (show p ≤ p+r by omega) t)
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt ht)] at b
    unfold wt
    rw [Nat.mul_assoc, Nat.mul_comm _ r]
    omega

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f n

/-- D is the positive occupancy deficit and N counts retries on
nonempty masks. Use a common scale for all expectations. Here p
is twice the copy mass plus the redraw mass r. -/
theorem accumulated (n p r : Nat) (D N : Nat → Nat) (start : D 0 = 0)
    (step : ∀ t, t < n → (p+r)*D (t+1) ≤ p*D t + r*N t) :
    (p+r)^n * sum (fun t => D (t+1)) n ≤ ((p+r)^n - p^n) * sum N n := by
  suffices h : ∀ t, t ≤ n →
      (p+r)^n * sum (fun t => D (t+1)) t + p*wt p r n t*D t ≤
        ((p+r)^n - p^n) * sum N t by
    have := h n (Nat.le_refl n)
    omega
  intro t
  induction t with
  | zero => simp [start, sum]
  | succ t ih =>
    intro ht
    have h := ih (Nat.le_of_succ_le ht)
    obtain ⟨a,b⟩ := weight p r n t ht
    have s := Nat.mul_le_mul_left (wt p r n t) (step t ht)
    rw [← Nat.mul_assoc, a, Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc,
      ← Nat.mul_assoc, Nat.mul_comm (wt p r n t) p] at s
    have z := Nat.mul_le_mul_right (N t) b
    rw [sum, sum, Nat.mul_add, Nat.mul_add]
    omega


/-- The geometric average is below the mean of its endpoints by
pairing opposite positions, after clearing both denominators. -/
theorem chord (a b x y : Nat) (ha : a ≤ x) (hb : b ≤ y) :
    a*y + x*b ≤ x*y + a*b := by
  have h := Nat.mul_le_mul_right (y-b) ha
  rw [Nat.mul_sub, Nat.mul_sub] at h
  have h₁ := Nat.mul_le_mul_left a hb
  have h₂ := Nat.mul_le_mul_left x hb
  omega

/-- A is mean rejections plus failures, y is mean delivery, G and Y
are the benchmark means, U is the terminal geometric factor times Y.
H retains any excess beyond the monotone lower bound on costs.
All nine quantities have a common nonnegative integer scale. -/
theorem support (A y G Y D K B H U : Nat)
    (high : 2*Y ≤ 31*G) (avg : 50*Y ≤ 93*G + 45*U)
    (deficitSum : Y*D + U*K ≤ Y*K)
    (attempts : G + 2*K + H ≤ A + 3*D + 9*B)
    (delivery : y + 3*K ≤ Y + 6*B) :
    31*G*y + 2*Y*Y + 13*Y*K + 31*Y*H ≤
      31*Y*A + 2*Y*y + 267*Y*B + 186*G*B := by
  have a := Nat.mul_le_mul_left (31*Y) attempts
  have b := Nat.mul_le_mul_left (31*G-2*Y) delivery
  rw [Nat.sub_mul, Nat.sub_mul] at b
  have c := Nat.mul_le_mul_right (y + 3*K) high
  have d := Nat.mul_le_mul_right (Y + 6*B) high
  have e := Nat.mul_le_mul_right K avg
  simp only [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_comm]
    at a b c d e deficitSum ⊢
  omega

end Routing.HeldRate

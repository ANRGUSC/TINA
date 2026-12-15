import Sea.SpareDrift

/-!
# A price at five quarters on the two-source, three-relay graph

All pairs of labels are matchable, so the same certificate applies to
the neighborhoods AB and BC. Counts suffice for the lower bound. No
controller implementing a policy is required to discard label identities.
-/

namespace Routing.SparePrice
open SpareDrift

abbrev Mark := Nat × Nat

structure Action where
  old : Nat
  new : Nat
  rejects : Nat

/-- Counts in a partial matching. Old marks used for admissions must
be live. Each truly new label is tested on either flag. -/
def legal (s : Mark) (a : Action) : Prop :=
  s.1+s.2 ≤ 3 ∧ a.old ≤ s.2 ∧ a.new+s.1+s.2 ≤ 3 ∧
    a.rejects ≤ s.1 ∧ a.old+a.new+a.rejects ≤ 2

def graph (P Q k : Nat) (red : 0 < Q) : Model Mark Unit Action where
  d := 3
  k := k
  P := P
  Q := Q
  U := 1
  D := 1
  redraw := red
  bits := by decide
  start := (0,0)
  known := fun s => min 3 (s.1+s.2)
  failed := fun s => min 3 s.1
  rank := fun s => min 2 s.2
  free := fun s _ => s.1+s.2 < 3
  hit := fun s _ => (s.1,s.2+1)
  miss := fun s _ => (s.1+1,s.2)
  advance := by intro s _ h; dsimp; omega
  capacity := by intro s; omega
  legal := legal
  sent := fun _ a => a.old+a.new
  rejected := fun _ a => a.rejects
  extra := fun _ a => List.replicate a.new ()
  fresh := fun s a => List.replicate (s.1+a.old+a.new) ()
  limits := by
    intro s a h
    unfold legal at h
    simp
    omega

/-- The first table is per slot and will be multiplied by b. The
second is per ten-slot epoch. Outside the triangle no state is legal. -/
def value (ten : Bool) (s : Mark) : Int :=
  if s.1+s.2 ≤ 3 then
    if ten then match s with
      | (0,0) => 0
      | (0,1) => -1610
      | (0,_) => -3215
      | (1,0) => 1610
      | (1,1) => -5
      | (1,_) => -1615
      | (2,0) => 3225
      | (2,_) => 1605
      | _ => 4845
    else 8*((s.1 : Int) - min 2 (s.2 : Int))
  else 0

/-- All one-bit tests are martingale steps except testing the last
label after two successes. Its expected increase is 4 or 800. -/
def before (ten : Bool) (s : Mark) (n : Nat) : Int :=
  value ten s + if s.1 = 0 ∧ s.2+n = 3 ∧ 0 < n
    then (if ten then 200 else 1) * 2^s.2 else 0

def top (ten : Bool) : Nat := if ten then 4845 else 24

theorem bounded (ten : Bool) (s : Mark) :
    -(top ten : Int) ≤ value ten s ∧ value ten s ≤ top ten := by
  have all : ∀ (b : Bool) (f l : Fin 4),
      -(top b : Int) ≤ value b (f,l) ∧ value b (f,l) ≤ top b := by decide
  by_cases h : s.1+s.2 ≤ 3
  · exact all ten ⟨s.1, by omega⟩ ⟨s.2, by omega⟩
  · simp only [value, if_neg h]
    omega

theorem probe (ten : Bool) (s : Mark) (h : s.1+s.2 < 3) :
    2 * value ten s ≤ value ten (s.1,s.2+1) + value ten (s.1+1,s.2) := by
  have all : ∀ (b : Bool) (f l : Fin 3), f.val+l.val < 3 →
      2 * value b (f,l) ≤ value b (f,l.val+1) + value b (f.val+1,l) := by decide
  exact all ten ⟨s.1, by omega⟩ ⟨s.2, by omega⟩ h

theorem batch (ten : Bool) (s : Mark) (n : Nat) (h : s.1+s.2 < 3) :
    2 * before ten s (n+1) ≤ before ten (s.1,s.2+1) n + before ten (s.1+1,s.2) n := by
  have all : ∀ (b : Bool) (f l k : Fin 3), f.val+l.val < 3 →
      2 * before b (f,l) (k.val+1) ≤
        before b (f,l.val+1) k + before b (f.val+1,l) k := by decide
  by_cases len : n < 3
  · exact all ten ⟨s.1, by omega⟩ ⟨s.2, by omega⟩ ⟨n, len⟩ h
  · have p : ¬ (s.1 = 0 ∧ s.2+(n+1) = 3 ∧ 0 < n+1) := by omega
    have q : ¬ (s.1 = 0 ∧ s.2+1+n = 3 ∧ 0 < n) := by omega
    simp only [before, if_neg p, if_neg q, Nat.succ_ne_zero, false_and,
      if_false, Int.add_zero]
    exact probe ten s h

theorem fresh (ten : Bool) (n : Nat) :
    before ten (0,0) n = if n=3 then (if ten then 200 else 1) else 0 := by
  cases ten <;> simp [before, value] <;> split <;> omega

/-- The only price-specific obligation left is a settled row for each
possible number of old live admissions. -/
def Rows (ten : Bool) (k scale F L : Nat) (H : Int) : Prop :=
  ∀ (s : Mark) (a : Nat), s.1+s.2 ≤ 3 → a ≤ s.2 → a ≤ 2 →
    H + (scale : Int)*value ten s ≤
      F*(k+1 : Int)*s.1 - L*((a : Int) + k*(min 2 s.2 : Nat)) +
        (scale : Int)*before ten (0,0) (s.1+a)

def certify (P Q k : Nat) (red : 0 < Q) (ten : Bool)
    (scale F L : Nat) (H : Int) (rows : Rows ten k scale F L H) :
    Certificate (graph P Q k red) where
  F := F
  L := L
  H := H
  M := scale * top ten
  V := fun s => scale * value ten s
  pre := fun s t => scale * before ten s t.length
  bounded := by
    intro s
    have a := Int.mul_le_mul_of_nonneg_left (bounded ten s).1 (Int.ofNat_nonneg scale)
    have b := Int.mul_le_mul_of_nonneg_left (bounded ten s).2 (Int.ofNat_nonneg scale)
    rw [Int.natCast_mul]
    rw [Int.mul_neg] at a
    exact ⟨a, b⟩
  base := by intro s; simp [before]
  probe := by
    intro s _ h
    have p := Int.mul_le_mul_of_nonneg_left (probe ten s h) (Int.ofNat_nonneg scale)
    simp only [graph, Int.natCast_one, Int.one_mul, show (1+1 : Int) = 2 by decide,
      Int.mul_left_comm (scale : Int) 2, Int.mul_add] at p ⊢
    exact p
  first := by
    intro s _ t h
    have p := Int.mul_le_mul_of_nonneg_left (batch ten s t.length h) (Int.ofNat_nonneg scale)
    simp only [graph, List.length_cons, Int.natCast_one, Int.one_mul,
      show (1+1 : Int) = 2 by decide, Int.mul_left_comm (scale : Int) 2, Int.mul_add] at p ⊢
    exact p
  lower := by
    intro s a _
    change -((scale*top ten : Nat) : Int) ≤ (scale : Int)*before ten (0,0) _
    rw [fresh]
    have p := Int.mul_nonneg (Int.ofNat_nonneg scale)
      (show 0 ≤ (if ((graph P Q k red).fresh s a).length = 3 then
        (if ten then (200 : Int) else 1) else 0) by cases ten <;> split <;> decide)
    omega
  settled := by
    intro s a h no
    change legal s a at h
    unfold legal at h
    simp only [graph, List.replicate_eq_nil_iff, List.length_replicate] at no ⊢
    rw [no, Nat.add_zero, Nat.add_zero, Nat.min_eq_right (show s.1 ≤ 3 by omega)]
    exact rows s a.old h.1 h.2.1 (by omega)

theorem short_rows (k : Nat) (len : k ≤ 8) :
    Rows false k (k+1) 7 9 (-2*(k+1 : Int)) := by
  intro s a good live fit
  have h : value false s = 8*((s.1 : Int) - (min 2 s.2 : Nat)) := by
    unfold value
    rw [if_pos good]
    simp only [Bool.false_eq_true, if_false]
    omega
  rw [h, fresh, Int.natCast_succ]
  have w : (s.1 : Int)+a ≤ 2 + (if s.1+a=3 then (if false then 200 else 1) else 0) := by
    simp only [Bool.false_eq_true, if_false]
    split <;> omega
  have p := Int.mul_le_mul_of_nonneg_left w (show 0 ≤ (k+1 : Int) by omega)
  have q := Int.mul_le_mul_of_nonneg_right
    (show (k+1 : Int) ≤ 9 by omega) (show 0 ≤ ((min 2 s.2 : Nat) : Int)-a by omega)
  simp only [show ((7 : Nat) : Int) = 7 by decide, show ((9 : Nat) : Int) = 9 by decide,
    Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_one,
    Int.mul_assoc, Int.mul_left_comm (k : Int) 8] at p q ⊢
  omega

theorem ten_rows : Rows true 9 1 142 180 (-385) := by
  have all : ∀ (f l : Fin 4) (a : Fin 3), f.val+l.val ≤ 3 → a.val ≤ l.val →
      -385 + (1 : Int)*value true (f,l) ≤
        (142 : Int)*(9+1 : Int)*f.val -
          (180 : Int)*((a.val : Int) + (9 : Int)*(min 2 l.val : Nat)) +
          (1 : Int)*before true (0,0) (f.val+a.val) := by decide
  intro s a good live fit
  exact all ⟨s.1, by omega⟩ ⟨s.2, by omega⟩ ⟨a, by omega⟩ good live

def short (P Q k : Nat) (red : 0 < Q) (len : k ≤ 8) : Certificate (graph P Q k red) :=
  certify P Q k red false (k+1) 7 9 (-2*(k+1 : Int)) (short_rows k len)

def ten (P Q : Nat) (red : 0 < Q) : Certificate (graph P Q 9 red) :=
  certify P Q 9 red true 1 142 180 (-385) ten_rows

/-- Common numerator of the finite-horizon allowance for three labels.
Divide by m·Q·(P+Q) to obtain the error on expected total score. -/
def allowance (P Q E m : Nat) (M C : Int) : Int :=
  (m : Int) * (E * ((Q : Int)*Q*C*4) +
    2*((P : Int)+Q)*((P : Int)+Q)*M + ((P : Int)+Q)*Q*C*3)

private theorem account {P Q k E m : Nat} {red : 0 < Q} {s : Mark} {w : Int}
    {c : Certificate (graph P Q k red)} (tree : c.history E s m w) :
    ((P : Int)+Q)*Q * ((m : Int)*E*c.H - w) ≤ allowance P Q E m c.M c.C := by
  have h := c.finite tree
  change (m : Int) * (E * (((P : Int)+Q)*Q*c.H - (Q : Int)*Q*c.C*4) -
    (2*((P : Int)+Q)*((P : Int)+Q)*c.M + ((P : Int)+Q)*Q*c.C*3)) ≤ ((P : Int)+Q)*Q*w at h
  unfold allowance
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc] at h ⊢
  omega

/-- The support for every epoch length b = k+1 through nine. The
arguments Y,T are weighted total deliveries and attempts. -/
theorem up_to_nine {P Q k E m : Nat} {red : 0 < Q} {len : k ≤ 8}
    {s : Mark} {Y T : Int}
    (tree : (short P Q k red len).history E s m (7*T-23*Y)) :
    ((P : Int)+Q)*Q * (23*Y - 7*T - 2*((m : Int)*E*(k+1 : Int))) ≤
      allowance P Q E m (24*(k+1 : Int)) (98*(k+1 : Int)) := by
  have h := account tree
  have big : ((short P Q k red len).M : Int) = 24*(k+1 : Int) := by
    change (((k+1)*24 : Nat) : Int) = _
    rw [Int.natCast_mul, Int.natCast_succ, Int.mul_comm]
    rfl
  have cost : (short P Q k red len).C = 98*(k+1 : Int) := by
    unfold Certificate.C
    rw [big]
    change ((-2*(k+1 : Int)).natAbs : Int) + 2*(24*(k+1 : Int)) +
      (k+1 : Int)*(7*3 + 9*3) = _
    rw [Int.ofNat_natAbs_of_nonpos (show -2*(k+1 : Int) ≤ 0 by omega)]
    omega
  rw [big, cost] at h
  have price : (short P Q k red len).H = -2*(k+1 : Int) := rfl
  rw [price, ← Int.mul_assoc _ (-2), Int.mul_comm _ (-2), Int.mul_assoc (-2)] at h
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega)
    (Int.mul_nonneg (by omega) (Int.ofNat_nonneg Q))) h

/-- At five quarters this yields the ratio 107/35 in the rare-redraw
limit. No strict positivity of the finite numerator is needed. -/
theorem floor_short {P Q k E m : Nat} {red : 0 < Q} {len : k ≤ 8}
    {s : Mark} {Y T : Int}
    (tree : (short P Q k red len).history E s m (7*T-23*Y))
    (floor : 5*((m : Int)*E*(k+1 : Int)) ≤ 4*Y) :
    ((P : Int)+Q)*Q*(107*Y-35*T) ≤
      5 * allowance P Q E m (24*(k+1 : Int)) (98*(k+1 : Int)) := by
  have x := Int.mul_le_mul_of_nonneg_left (up_to_nine tree) (show (0 : Int) ≤ 5 by decide)
  rw [Int.mul_left_comm] at x
  apply Int.le_trans _ x
  exact Int.mul_le_mul_of_nonneg_left (by omega)
    (Int.mul_nonneg (by omega) (Int.ofNat_nonneg Q))

/-- With ten slots, the controller may still learn the flag after slot
one. This line supports the relaxed problem. -/
theorem at_ten {P Q E m : Nat} {red : 0 < Q} {s : Mark} {Y T : Int}
    (tree : (ten P Q red).history E s m (142*T-464*Y)) :
    ((P : Int)+Q)*Q * (464*Y - 142*T - 385*((m : Int)*E)) ≤
      allowance P Q E m 4845 19735 := by
  have h := account tree
  have price : (ten P Q red).H = -385 := rfl
  have big : ((ten P Q red).M : Int) = 4845 := by
    change ((1*4845 : Nat) : Int) = 4845
    decide
  have cost : (ten P Q red).C = 19735 := by
    unfold Certificate.C
    rw [big, price]
    change ((-385 : Int).natAbs : Int) + 2*4845 + (9+1 : Int)*(142*3 + 180*3) = _
    decide
  rw [big, cost, price, Int.mul_comm _ (-385)] at h
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega)
    (Int.mul_nonneg (by omega) (Int.ofNat_nonneg Q))) h

theorem floor_ten {P Q E m : Nat} {red : 0 < Q} {s : Mark} {Y T : Int}
    (tree : (ten P Q red).history E s m (142*T-464*Y))
    (floor : 50*((m : Int)*E) ≤ 4*Y) :
    ((P : Int)+Q)*Q*(2*(1083*Y-355*T)) ≤ 5 * allowance P Q E m 4845 19735 := by
  have x := Int.mul_le_mul_of_nonneg_left (at_ten tree) (show (0 : Int) ≤ 5 by decide)
  rw [Int.mul_left_comm] at x
  apply Int.le_trans _ x
  exact Int.mul_le_mul_of_nonneg_left (by omega)
    (Int.mul_nonneg (by omega) (Int.ofNat_nonneg Q))

end Routing.SparePrice

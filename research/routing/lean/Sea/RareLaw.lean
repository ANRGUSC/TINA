import Sea.Recency

/-!
# Loss relative to dead time

The storage comparison permits arbitrary slot commands. A different
comparison concerns held commands and an arbitrary common continuation.
The final calculation uses the recency sender on a two-lane live set.
-/

namespace Routing.RareLaw

open Epoch Decision

/-! ## Storage and absolute errors -/

variable {n : Nat}

structure Segment (n : Nat) where
  mask : Mask n
  commands : List (Fin n)

def Segment.tape (s : Segment n) : List (Event n) :=
  s.commands.map fun a => ⟨a, s.mask⟩

def Segment.base (s : Segment n) := if pop s.mask = 0 then s.commands.length else 0

def Segment.credit (s : Segment n) := if pop s.mask = 0 then n else 0

private theorem dead_delivered (s : State n) (x : Mask n) (l : List (Fin n)) (hx : pop x = 0) :
    (run s (Segment.tape ⟨x,l⟩)).delivered = s.delivered := by
  have hx0 : x = fun _ => false := by
    funext i
    cases hi : x i
    · rfl
    · have := (pop_pos x).mpr ⟨i,hi⟩
      omega
  subst x
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [show run s (Segment.tape ⟨fun _ => false, a :: l⟩) =
      run (slot s ⟨a,fun _ => false⟩) (Segment.tape ⟨fun _ => false,l⟩) by rfl, ih]
    simp [slot]

private theorem increasing (s : State n) (t : List (Event n)) :
    s.loss ≤ (run s t).loss := by
  induction t generalizing s with
  | nil => exact Nat.le_refl _
  | cons e t ih =>
    apply Nat.le_trans _ (ih (slot s e))
    rw [slot_loss]
    omega

theorem segment (s : State n) (z : Segment n) :
    s.loss + z.base ≤ (run s z.tape).loss + z.credit := by
  by_cases hx : pop z.mask = 0
  · have h := (run_balance s z.tape).1
    have hd : (run s z.tape).delivered = s.delivered :=
      dead_delivered s z.mask z.commands hx
    have hl : z.tape.length = z.commands.length := List.length_map _
    have hp := pop_le (run s z.tape).q
    simp only [Segment.base, Segment.credit, hx, if_true]
    omega
  · simpa [Segment.base, Segment.credit, hx] using increasing s z.tape

/-- Consecutive segments may have the same mask. The credit is paid
once per dead segment, independently of its length and commands. -/
theorem storage (s : State n) (zs : List (Segment n)) :
    s.loss + (zs.map Segment.base).sum ≤
    (run s (zs.flatMap Segment.tape)).loss + (zs.map Segment.credit).sum := by
  induction zs generalizing s with
  | nil => simp [run]
  | cons z zs ih =>
    rw [List.flatMap_cons, show run s (z.tape ++ zs.flatMap Segment.tape) =
      run (run s z.tape) (zs.flatMap Segment.tape) by simp [run]]
    have := segment s z
    have := ih (run s z.tape)
    simp only [List.map_cons, List.sum_cons]
    omega

def distance (l b : Nat) := (l - b) + (b - l)

/-- Any one-sided bound on expected loss implies an absolute error
bound after adding twice the mean segment credit. Clear denominators
by using arbitrary natural weights on complete traces. -/
theorem absolute_total {W : Type} (P : Law W) (L B C : W → Nat) (K : Nat)
    (bound : ∀ w, P.live w → B w ≤ L w + C w)
    (mean : P.total L ≤ P.total B + K) :
    P.total (fun w => distance (L w) (B w)) ≤ K + 2 * P.total C := by
  have h : P.total (fun w => distance (L w) (B w) + B w) ≤
      P.total (fun w => L w + 2 * C w) := by
    apply P.total_le
    intro w hw
    have := bound w hw
    unfold distance
    omega
  rw [Law.total_add, Law.total_add, ← Law.scale] at h
  omega

/-! ## Correcting one command with a fixed future tape -/

open Three

def extra (q u : M) : M := fun i => q i && !u i

def routeFee (i k : A) (u : M) : Nat :=
  if i = k ∨ u k = true then 0 else 1

def held : List (A × M) → A → M → Nat
  | [], _, _ => 0
  | (j,x) :: t, i, q => charge 3 q i j x + held t j (residue q j x)

private theorem spent (q u : M) (j : A) (x : M) :
    pop (extra (residue q j x) (residue u j x)) + (extra q u j).toNat ≤
    pop (extra q u) := by
  let v := extra (residue q j x) (residue u j x)
  have h : pop (fill v j) ≤ pop (fill (extra q u) j) := by
    apply List.countP_mono_left
    intro i _ hi
    by_cases he : i = j
    · simp [fill, he]
    · simp [fill, v, extra, residue, he] at hi ⊢
      cases hx : x i <;> simp [hx] at hi <;> simp [hi]
  have hz : v j = false := by simp [v, extra, residue]
  have h₀ := pop_fill v j
  have h₁ := pop_fill (extra q u) j
  rw [hz, Bool.toNat_false] at h₀
  change pop v + (extra q u j).toNat ≤ _
  omega

private theorem step (q u : M) (i k j : A) (x : M) :
    charge 3 q i j x ≤ charge 3 u k j x + (extra q u j).toNat + routeFee i k u := by
  by_cases h : k = j
  · subst k
    by_cases hi : i = j <;> cases hq : q j <;> cases hu : u j <;> cases hx : x j <;>
      simp [charge, extra, routeFee, hi, hq, hu, hx]
  · suffices charge 3 q i j x ≤ charge 3 u k j x + (extra q u j).toNat by omega
    by_cases hi : i = j <;> cases hq : q j <;> cases hu : u j <;> cases hx : x j <;>
      simp [charge, extra, hi, h, hq, hu, hx]

theorem continuation (t : List (A × M)) (i k : A) (q u : M) :
    held t i q ≤ held t k u + pop (extra q u) + routeFee i k u := by
  induction t generalizing i k q u with
  | nil => simp [held]
  | cons e t ih =>
    rcases e with ⟨j,x⟩
    have h := ih j j (residue q j x) (residue u j x)
    simp only [routeFee, true_or, if_true, Nat.add_zero] at h
    have := spent q u j x
    have := step q u i k j x
    rw [held, held]
    omega

/-- The old command j would miss. Correcting to a working route k
saves at least one drop, even if every later command is unchanged. -/
theorem repair (t : List (A × M)) (i j k : A) (q x : M)
    (hj : x j = false) (hk : x k = true) :
    held ((k,x) :: t) i q + 1 ≤ held ((j,x) :: t) i q := by
  have h := continuation t k j (residue q k x) (residue q j x)
  have he : extra (residue q k x) (residue q j x) = fun _ => false := by
    funext b
    by_cases hb : b = k
    · simp [extra, residue, hb, hk]
    · cases hq : q b <;> cases hx : x b <;> simp [extra, residue, hb, hx, hq]
  have hf : routeFee k j (residue q j x) = 0 := by simp [routeFee, residue, hj]
  rw [he, pop_zero, hf] at h
  have h₁ : charge 3 q i j x ≥ 2 := by simp [charge, hj]
  have h₂ : charge 3 q i k x ≤ 1 := by
    cases hq : q k <;> simp [charge, hk, hq] <;> split <;> omega
  rw [held, held]
  omega

/-- In an arbitrary mask the price of changing one command is at
most four, including all later losses. -/
theorem repair_risk (t : List (A × M)) (i j k : A) (q x : M) :
    held ((k,x) :: t) i q ≤ held ((j,x) :: t) i q + 4 := by
  have h := continuation t k j (residue q k x) (residue q j x)
  let u := extra (residue q k x) (residue q j x)
  have hp : pop u + (q k).toNat ≤ 1 := by
    have hs : pop u ≤ pop (fill (fun _ => false) k) := by
      apply List.countP_mono_left
      intro b _ hb
      by_cases he : b = k
      · simp [fill, he]
      · cases hq : q b <;> cases hx : x b <;> simp [u, extra, residue, he, hx, hq] at hb
    have hm := pop_fill (fun _ => false) k
    simp at hm
    cases hq : q k
    · simp
      omega
    · have hz : u = fun _ => false := by
        funext b
        by_cases he : b = k
        · subst b
          cases hx : x k <;> simp [u, extra, residue, hx, hq]
        · cases hy : q b <;> cases hx : x b <;> simp [u, extra, residue, he, hx, hy]
      simp [hz]
  have hs : charge 3 q i k x ≤ 2 + (q k).toNat := by
    cases hx : x k <;> simp [charge, hx] <;> split <;> omega
  have hf : routeFee k j (residue q j x) ≤ 1 := by unfold routeFee; split <;> omega
  rw [held, held]
  unfold u at hp
  omega

/-! ## The strict win weights at an isolated redraw -/

open Recency

def bc := bits false true true
def ready : Memory := ⟨1, bits true false false, 0⟩

private theorem memory_eq (s : Memory) (i : A) (a b c : Bool) (o : Order)
    (hi : s.old = i) (hq : bits (s.q 0) (s.q 1) (s.q 2) = bits a b c)
    (ho : s.order = o) : s = ⟨i,bits a b c,o⟩ := by
  rw [eta] at hq
  cases s
  simp_all

theorem setup_bc :
    rule.drop rule.start bc = 1 ∧ rule.next rule.start bc = ready ∧
    rule.drop ready bc = 0 ∧ rule.next ready bc = ready := by
  refine ⟨rfl, ?_, rfl, ?_⟩ <;> apply memory_eq <;> rfl

private theorem check_after : ∀ a b c : Bool, let x := bits a b c
    pop x ≠ 0 → rule.drop ready x = (!x 1).toNat ∧ rule.credit ready x = 0 := by
  decide

theorem after_bc (x : M) (hx : pop x ≠ 0) :
    rule.drop ready x = (!x 1).toNat ∧ rule.credit ready x = 0 := by
  have h := check_after (x 0) (x 1) (x 2)
  rw [eta] at h
  exact h hx

theorem lag_one (i j : A) (x : M) (hj : x j = true) (hi : x i = true → j = i) :
    held [(i,x),(j,x)] i (fun _ => false) = 3 * (!x i).toNat := by
  cases he : x i
  · have hij : i ≠ j := by intro h; rw [h, hj] at he; contradiction
    simp [held, charge, residue, he, hj, hij, Ne.symm hij]
  · subst_vars
    rw [hi he]
    simp [held, charge, residue, he]

def win (i : A) (x : M) : Nat :=
  if pop x = 0 then 0 else if 3 * (!x i).toNat < rule.drop ready x then 1 else 0

theorem win_weights : law.total (win 1) = 0 ∧ law.total (win 2) = 10 := by decide

/-! ## Finite endpoint probabilities -/

def mark (d : Bool) (x : M) : Nat := if decide (pop x = 0) = d then 1 else 0

def weight (d : Bool) : Nat := if d then 1 else 31

/-- Starting in x, test its label and all n subsequent labels.
Copy and redraw have integer weights a and b. Each transition
carries the common denominator 32(a+b). -/
def constantLabel (a b : Nat) (d : Bool) : Nat → M → Nat
  | 0, x => mark d x
  | n+1, x => mark d x * (32*a * constantLabel a b d n x +
      b * law.total (constantLabel a b d n))

theorem mark_weight : ∀ d, law.total (mark d) = weight d := by decide

theorem atom_row (a b : Nat) (d : Bool) (n : Nat) (x : M) :
    constantLabel a b d n x = (32*a + b*weight d)^n * mark d x := by
  induction n generalizing x with
  | zero => simp [constantLabel]
  | succ n ih =>
    rw [constantLabel, show constantLabel a b d n =
      (fun y => (32*a + b*weight d)^n * mark d y) from funext ih,
      ← Law.scale, mark_weight, Nat.pow_succ]
    by_cases h : decide (pop x = 0) = d
    · simp only [mark, h, if_true, Nat.mul_one, Nat.one_mul, Nat.mul_add]
      congr 1 <;> ac_rfl
    · simp [mark, h]

theorem atom_total (a b : Nat) (d : Bool) (n : Nat) :
    law.total (constantLabel a b d n) = (32*a + b*weight d)^n * weight d := by
  rw [show constantLabel a b d n =
    (fun y => (32*a + b*weight d)^n * mark d y) from funext (atom_row a b d n),
    ← Law.scale, mark_weight]

/-! ## Optimal actions in the last known mask -/

def gain (j k : A) (x : M) := if x j = false ∧ x k = true then 1 else 0

/-- A fixed command j is strictly beaten if a correction to k saves
at least one loss on more than four fifths of the conditional mass. -/
theorem exclude {W : Type} (P : Law W) (x : W → M) (q : W → M)
    (t : W → List (A × M)) (i j k : A)
    (h : 4 * P.mass < 5 * P.total (fun w => gain j k (x w))) :
    P.total (fun w => held ((k,x w) :: t w) i (q w)) <
    P.total (fun w => held ((j,x w) :: t w) i (q w)) := by
  have hp : P.total (fun w => held ((k,x w) :: t w) i (q w) + 5 * gain j k (x w)) ≤
      P.total (fun w => held ((j,x w) :: t w) i (q w) + 4 * 1) := by
    apply P.total_le
    intro w _
    unfold gain
    split
    · rename_i hw
      have := repair (t w) i j k (q w) (x w) hw.1 hw.2
      omega
    · have := repair_risk (t w) i j k (q w) (x w)
      omega
  rw [Law.total_add, Law.total_add, ← Law.scale, ← Law.scale] at hp
  unfold Law.mass at h
  omega

theorem retain (t : List (A × M)) (i k : A) (q x : M)
    (hi : q i = false) (hk : k ≠ i) :
    held ((i,x) :: t) i q + (x i).toNat = held ((i,x) :: t) k q := by
  cases hx : x i <;> simp [held, charge, hi, hx, hk, Nat.add_assoc] <;> omega

/-- Compare action j on a full queue to action k on an empty one.
Relabel the second experiment by interchanging j and k before the
comparison. The incoming queue vectors then differ at just these lanes. -/
def exchange (q : M) (j k : A) : M :=
  fun i => if i = j then false else if i = k then true else q i

theorem fill_bound (t : List (A × M)) (i u j k : A) (q x : M)
    (hj : q j = true) (hk : q k = false) (hu : u ≠ j) :
    held ((j,x) :: t) u (exchange q j k) + (!x j).toNat ≤
    held ((j,x) :: t) i q + (!x k).toNat := by
  have h := continuation t j j (residue (exchange q j k) j x) (residue q j x)
  simp only [routeFee, true_or, if_true, Nat.add_zero] at h
  let v := extra (residue (exchange q j k) j x) (residue q j x)
  have hp : pop v ≤ (!x k).toNat := by
    have hne : k ≠ j := by intro he; rw [he, hj] at hk; contradiction
    have he : pop v ≤ pop (fun z => (!x k) && decide (z = k)) := by
      apply List.countP_mono_left
      intro z _ hz
      by_cases hzk : z = k
      · subst z
        simpa [v, extra, residue, exchange, hk, hne] using hz
      · by_cases hzj : z = j
        · simp [v, extra, residue, hzj] at hz
        · cases hq : q z <;> cases hx : x z <;>
            simp [v, extra, residue, exchange, hq, hx, hzj, hzk] at hz
    cases hx : x k
    · have hm := pop_fill (fun _ => false) k
      simp [fill] at hm
      simp [hx] at he ⊢
      exact Nat.le_trans he (Nat.le_of_eq hm)
    · simpa [hx] using he
  have hd : charge 3 (exchange q j k) u j x + (!x j).toNat = charge 3 q i j x := by
    cases hx : x j <;> simp [charge, exchange, hx, hu, hj]
  unfold v at hp
  rw [held, held]
  omega

theorem prefer_empty {W : Type} (P : Law W) (x : W → M)
    (t : W → List (A × M)) (i u j k : A) (q : M)
    (hj : q j = true) (hk : q k = false) (hu : u ≠ j)
    (symm : P.total (fun w => (!x w j).toNat) = P.total (fun w => (!x w k).toNat)) :
    P.total (fun w => held ((j,x w) :: t w) u (exchange q j k)) ≤
    P.total (fun w => held ((j,x w) :: t w) i q) := by
  have h := P.total_le (fun w _ => fill_bound (t w) i u j k q (x w) hj hk hu)
  rw [Law.total_add, Law.total_add, symm] at h
  omega

/-! ## Exit from a full dead run -/

def dead := bits false false false
def jam : Memory := ⟨2, bits true true true, 0⟩

theorem jammed :
    rule.drop rule.start dead = 1 ∧
    rule.drop (rule.next rule.start dead) dead = 2 ∧
    rule.next (rule.next rule.start dead) dead = jam ∧
    rule.drop jam dead = 3 ∧ rule.next jam dead = jam := by
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩ <;> apply memory_eq <;> rfl

private theorem check_jam : ∀ a b c : Bool, let x := bits a b c
    pop x ≠ 0 → rule.drop jam x = 1 + (!x 2).toNat ∧ rule.credit jam x = 0 := by
  decide

theorem after_jam (x : M) (hx : pop x ≠ 0) :
    rule.drop jam x = 1 + (!x 2).toNat ∧ rule.credit jam x = 0 := by
  have h := check_jam (x 0) (x 1) (x 2)
  rw [eta] at h
  exact h hx

theorem full_fee (i j : A) (x : M) :
    charge 3 (fun _ => true) i j x = 1 + 2 * (!x j).toNat := by
  simp [charge, Nat.add_comm]

theorem full_lag (i j k : A) (x : M) (hk : x k = true) (hj : x j = true → k = j) :
    held [(j,x),(k,x)] i (fun _ => true) = 1 + 3 * (!x j).toNat := by
  rw [held, full_fee]
  cases he : x j
  · have hne : j ≠ k := by intro h; rw [h, hk] at he; contradiction
    simp [held, charge, residue, he, hk, hne]
  · rw [hj he]
    simp [held, charge, residue, he]

def escapeWin (i : A) (d : Nat) (x : M) : Nat :=
  if pop x = 0 then 0 else if 1 + d * (!x i).toNat < rule.drop jam x then 1 else 0

theorem escape_weights :
    law.total (escapeWin 2 2) = 0 ∧ law.total (escapeWin 1 2) = 10 ∧
    law.total (escapeWin 2 3) = 0 ∧ law.total (escapeWin 1 3) = 10 := by decide

end Routing.RareLaw

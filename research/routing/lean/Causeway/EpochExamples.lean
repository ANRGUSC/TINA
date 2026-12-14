import Sea.Frozen

/-!
# Five checks from relay slot transitions

A, B and C are 0, 1 and 2. The three bits of a mask have weights 1, 2
and 4 respectively. All probabilities are cleared by integer masses.
-/

namespace Routing.EpochExamples

open Epoch Three

def code (x : M) : Nat := (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat

/-- Expand every held command into three physical slots, with a single
recovery at the end when reading the ledger. -/
def held (t : List (Event 3)) : State 3 := run (start 0) (expand 3 t)

theorem compressed (t : List (Event 3)) : held t = replay 3 (start 0) t :=
  run_expand (by decide) (start 0) t

def ledger (s : State 3) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (s.setup, s.rejected, s.failed, pop s.q, (recover s).delivered, (recover s).attempts)

def empty := bits false false false
def onlyA := bits true false false
def bothAB := bits true true false
def full := bits true true true

/-! ## 1. Six offers under two independent draws -/

/-- The new traffic report is the first mask's A bit. Earlier monitoring
samples can be fixed as private randomness when the masks are independent. -/
def two (a b c : A) (x y : M) : State 3 :=
  held [⟨a,x⟩, ⟨if x 0 then c else b, y⟩]

def threeTicks (s : State 3) (x : M) := tick (tick (tick s x) x) x

def simple (x y : M) : State 3 := threeTicks (threeTicks (start 0) x) y

def pooled (play : M → M → State 3) (f : State 3 → Nat) : Nat :=
  law.total fun x => law.total fun y => f (recover (play x y))

def totals (play : M → M → State 3) : Nat × Nat × Nat :=
  (pooled play State.loss, pooled play State.delivered, pooled play State.attempts)

set_option maxHeartbeats 2400000 in
theorem controls :
    totals (two 0 1 0) = (2304,3840,13056) ∧
    totals (two 1 0 0) = (3072,3072,9984) ∧
    totals simple = (1216,4928,14192) := by decide +kernel

set_option maxHeartbeats 4800000 in
theorem held_minima :
    ∀ a b c : A, let (d,y,t) := totals (two a b c)
      2304 ≤ d ∧ (d = 2304 → 13056 ≤ t) ∧ 0 < y ∧ 13*y ≤ 4*t := by decide +kernel

/-! ## 2. A packet survives two route changes -/

def changeBack (i : A) := held [⟨0,empty⟩, ⟨1,empty⟩, ⟨i,empty⟩]

theorem carry :
    code (held [⟨0,empty⟩, ⟨1,empty⟩]).q = 3 ∧
    ledger (changeBack 0) = (2,5,14,2,2,23) ∧
    ledger (changeBack 1) = (1,6,14,2,2,24) ∧
    ledger (changeBack 2) = (2,4,16,3,3,26) := by decide +kernel

/-! ## 3. A late bit changes the price of returning -/

def reports (x y : M) := (x 0, x 1, y 0)

def beforeLast (x y : M) := held [⟨2,x⟩, ⟨1,y⟩]

def cbc (x : M) := held [⟨2,x⟩, ⟨1,onlyA⟩, ⟨2,empty⟩]

theorem hidden :
    reports bothAB onlyA = reports full onlyA ∧
    code (beforeLast bothAB onlyA).q = 6 ∧ code (beforeLast full onlyA).q = 2 ∧
    ledger (cbc bothAB) = (3,4,13,2,2,21) ∧
    ledger (cbc full) = (3,2,7,2,4,17) := by decide +kernel

/-- Sum the final charge over all histories in the same observed cell. -/
def cell (f : State 3 → M → Nat) :=
  law.total fun x => law.total fun y =>
    if reports x y = (true,true,true) then
      law.total fun z => f (beforeLast x y) z
    else 0

def finalCost (i : A) := cell fun s z => charge 3 s.q s.old i z

theorem last_review :
    cell (fun _ _ => 1) = 3072 ∧
    finalCost 0 = 4608 ∧ finalCost 1 = 4992 ∧ finalCost 2 = 5408 := by decide +kernel

/-! ## 4. One history-dependent deviation -/

/-- Only pre-offer queue masks are used for the override at offer four.
All earlier and later choices are the same least-occupied rule. -/
def override (repair : Bool) (prior : List Nat) (b : A) (q : M) : A :=
  if repair && (prior ++ [code q]) == [0,1,1,3] then 1 else choose b q

def next (repair : Bool) (x : M) : A :=
  let s := start (0 : A)
  let u := tick s x
  let v := tick u x
  let w := tick v x
  override repair [code s.q, code u.q, code v.q] w.old w.q

def middle (repair : Bool) (x y : M) : State 3 :=
  let s := threeTicks (start 0) x
  tick (tick (slot s ⟨next repair x, y⟩) y) y

def finish (repair : Bool) (x y z : M) := threeTicks (middle repair x y) z

theorem deviation :
    next false empty = 2 ∧ next true empty = 1 ∧
    (middle false empty onlyA).loss = 3 ∧ (middle true empty onlyA).loss = 3 ∧
    code (middle false empty onlyA).q = 6 ∧ code (middle true empty onlyA).q = 2 ∧
    ledger (finish false empty onlyA empty) = (3,2,18,3,4,28) ∧
    ledger (finish true empty onlyA empty) = (3,1,14,3,5,25) := by decide +kernel

/-- Both branches have mass 32. A redraw may return the mask just seen. -/
def transition (copy : Bool) (x : M) (f : M → Nat) : Nat :=
  if copy then 32 * f x else law.total f

def score (repair c₁ c₂ : Bool) : Nat :=
  law.total fun x => transition c₁ x fun y => transition c₂ y fun z =>
    (finish repair x y z).loss

set_option maxHeartbeats 4800000 in
theorem deviations :
    score false false false = 59036 ∧ score true false false = 58976 ∧
    score false false true = 44032 ∧ score true false true = 44032 ∧
    score false true false = 41152 ∧ score true true false = 46272 ∧
    score false true true = 26624 ∧ score true true true = 31744 := by decide +kernel

/-- Independent copy flags with weights c for copy and r for redraw.
The common denominator is 32³(c+r)². -/
def mixture (repair : Bool) (c r : Nat) : Nat :=
  (r*r) * score repair false false + (r*c) * score repair false true +
  (c*r) * score repair true false + (c*c) * score repair true true

theorem improvement_iff (c r : Nat) :
    mixture true c r < mixture false c r ↔ 256 * (c * (c+r)) < 3 * (r*r) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := deviations
  simp only [mixture, h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈, Nat.mul_add]
  omega

/-! ## 5. The frozen endpoint, three holds -/

def reported (x : M) : List A :=
  if x 0 then [0,0,0] else if x 1 then [1,1,1] else if x 2 then [2,2,2] else [0,1,2]

theorem endpoint :
    (∀ π : Frozen.Plan, (∀ x, (π x).length = 3) → 21 ≤ Frozen.heldLoss 3 π) ∧
    (∀ x, (reported x).length = 3) ∧ Frozen.heldLoss 3 reported = 21 ∧
    (∀ π : Frozen.Policy, 26 ≤ Frozen.queueLoss 9 π) ∧
    Frozen.queueLoss 9 Frozen.greedy = 26 := by
  refine ⟨(Frozen.held_optimum (by decide : 2 ≤ 3) (by decide : 0 < 3)).1,
    ?_, by decide, (Frozen.queue_optimum 9).1, (Frozen.queue_optimum 9).2⟩
  intro x
  unfold reported
  split
  · rfl
  split
  · rfl
  split <;> rfl

end Routing.EpochExamples

import Std

/-!
# A hidden redraw with dependent bits on the graph AB,C

The bits of a mask are A = 1, B = 2, C = 4. A hold has two slots.
The price is two, hence the total number sent in both slots enters
the per-slot copy reward with coefficient one. Each failed resident
costs one. All values are in units of 1/1920.
-/

namespace Routing.ReturnExample

abbrev Mask := Fin 8
abbrev Value := Nat → Nat → Int

def unit : Int := 1920

def size (x : Nat) : Int := ↑(x % 2 + x / 2 % 2 + x / 4 % 2)

/-- Weights of masks 0 through 7. The three masks with two live bits
each have mass 9/32. Every other mask has mass 1/32. -/
def fresh (v : Nat → Int) : Int :=
  v 0 + v 1 + v 2 + 9 * v 3 + v 4 + 9 * v 5 + 9 * v 6 + v 7

def mass (f l : Nat) : Int :=
  fresh fun x => if (x &&& f) = 0 ∧ (x &&& l) = l then 1 else 0

abbrev Valid (f l : Nat) : Prop := (f &&& l) = 0
abbrev Send (l a : Nat) : Prop := (a &&& l) = a ∧ (a &&& 3) ≠ 3
abbrev Free (f l i : Nat) : Prop := ((f ||| l) &&& 2^i) = 0

/-- Multiply a conditional probe value by the mass of the current marks. -/
def probe (v : Value) (f l i : Nat) : Int :=
  let b := 2^i
  mass (f+b) l * v (f+b) l + mass f (l+b) * v f (l+b)

/-- All residents retry on opening. A changed bit still reveals the
entire first batch. Only agreement reveals the second batch. -/
def observed (f a b x : Nat) : Nat :=
  let first := f ||| a
  if (first &&& x) = a then first ||| b else first

/-- Multiply the hold value by 32, the total mass of a fresh draw. -/
def hold (prev : Value) (f a b : Nat) : Int :=
  32 * unit * (size a + size b - size f) +
    fresh fun x =>
      let seen := observed f a b x
      prev (seen &&& (7 - x)) (seen &&& x)

def table : Nat → Nat → Int × Int
  | 0, 0 => (4440, 8655)
  | 0, 1 => (4800, 9240)
  | 0, 2 => (4800, 9240)
  | 0, 3 => (3840, 8280)
  | 0, 4 => (6432, 10572)
  | 0, 5 => (7680, 12120)
  | 0, 6 => (7680, 12120)
  | 0, 7 => (7680, 12120)
  | 1, 0 => (3840, 7680)
  | 1, 2 => (5184, 9024)
  | 1, 4 => (5184, 9024)
  | 1, 6 => (5760, 9600)
  | 2, 0 => (3840, 7680)
  | 2, 1 => (5184, 9024)
  | 2, 4 => (5184, 9024)
  | 2, 5 => (5760, 9600)
  | 3, 0 => (-2880, 960)
  | 3, 4 => (0, 3840)
  | 4, 0 => (1120, 5460)
  | 4, 1 => (1920, 6360)
  | 4, 2 => (1920, 6360)
  | 4, 3 => (1920, 6360)
  | 5, 0 => (-2880, 960)
  | 5, 2 => (0, 3840)
  | 6, 0 => (-2880, 960)
  | 6, 1 => (0, 3840)
  | 7, 0 => (-5760, -1920)
  | _, _ => (0, 0)

def one : Value := fun f l => (table f l).1
def two : Value := fun f l => (table f l).2

/-- Upper inequalities and an attaining action at each marked state. -/
abbrev Bellman (prev v : Value) : Prop :=
  ∀ f l : Mask, Valid f l →
    (∀ i : Fin 3, Free f l i → probe v f l i ≤ mass f l * v f l) ∧
    (∀ a b : Mask, Send l a → Send l b → hold prev f a b ≤ 32 * v f l) ∧
    ((∃ i : Fin 3, Free f l i ∧ probe v f l i = mass f l * v f l) ∨
      ∃ a b : Mask, Send l a ∧ Send l b ∧ hold prev f a b = 32 * v f l)

/-- Search finite witnesses directly so that a tight row is checked computationally. -/
local instance finiteExists :
    {n : Nat} → (p : Fin n → Prop) → [DecidablePred p] → Decidable (∃ i, p i)
  | 0, _, _ => isFalse fun ⟨i, _⟩ => i.elim0
  | n + 1, p, h =>
    letI : Decidable (∃ i : Fin n, p i.succ) :=
      @finiteExists n (fun i => p i.succ) (fun i => h i.succ)
    decidable_of_iff _ (Fin.exists_fin_succ (P := p)).symm

set_option maxHeartbeats 4000000

theorem positive : mass 0 0 = 32 ∧ ∀ f l : Mask, Valid f l → 0 < mass f l := by
  decide +kernel

theorem roundOne : Bellman (fun _ _ => 0) one := by decide +kernel

theorem roundTwo : Bellman one two := by decide +kernel

/-- At AB, probing the only available label loses. Only the two
constant nonempty schedules are tight, including all possible idles. -/
theorem atPair :
    (∀ i : Fin 3, Free 0 3 i → probe two 0 3 i < mass 0 3 * two 0 3) ∧
    (∀ a b : Mask, Send 3 a → Send 3 b →
      (hold one 0 a b = 32 * two 0 3 ↔ a = b ∧ (a = 1 ∨ a = 2))) := by
  decide +kernel

/-- At either tight hold, agreement has positive probability. The
actual marks lose one label. Both keeping the hold and taking any
first probe from the erased old marks are strictly suboptimal there. -/
theorem failedReturn :
    ∀ a b : Mask, Send 3 a → Send 3 b → hold one 0 a b = 32 * two 0 3 →
      let p := a.val ||| b.val
      mass 0 p = 20 ∧
      (∀ x : Mask, (p &&& x.val) = p → observed 0 a b x = p) ∧
      hold one 0 a b < 32 * two 0 p ∧
      (∀ i : Fin 3, Free 0 p i → (2^i.val &&& 3) ≠ 0 →
        probe two 0 p i < mass 0 p * two 0 p) := by
  decide +kernel

/-- Exact values at AB and A, including the two losses at A. -/
theorem losses :
    2 * one 0 1 = 5 * unit ∧ one 0 3 = 2 * unit ∧
    16 * two 0 3 = 69 * unit ∧ 16 * two 0 1 = 77 * unit ∧
    32 * hold one 0 1 2 = 135 * unit * 32 ∧
    80 * probe two 0 3 2 = 289 * unit * mass 0 3 ∧
    probe two 0 1 2 = mass 0 1 * two 0 1 ∧
    2 * (32 * two 0 1 - hold one 0 1 1) = 32 * unit ∧
    160 * (mass 0 1 * two 0 1 - probe two 0 1 1) = 49 * unit * mass 0 1 := by
  decide +kernel

end Routing.ReturnExample

import Sea.Three

/-!
# Potential of the next exit test

All prices, potentials and slopes are signed numerators on a common
scale. Tests use the actual admitted set, including residents on a
switch. A fresh mask has the eight weights of Three.law.
-/

namespace Routing.RateProbe

open Epoch Three

structure Values where
  a : Int
  b : Int
  c : Int
  d : Int

def Values.get (v : Values) : Nat → Int
  | 0 => v.a
  | 1 => v.b
  | 2 => v.c
  | _ => v.d

/-- All earlier tests of this mask failed. -/
structure Mean (v u : Values) : Prop where
  empty : 32*u.a = 16*v.a + 10*v.b + 5*v.c + v.d
  one : 16*u.b = 10*v.b + 5*v.c + v.d
  two : 6*u.c = 5*v.c + v.d
  three : u.d = v.d

/-- Conditional mass of answer b on lane i, with q already known blocked. -/
def hits (q : M) (i : A) (b : Bool) :=
  law.total fun x => if pop (fun j => q j && x j) = 0 ∧ x i = b then 1 else 0

def good : Nat → Nat
  | 0 => 16
  | 1 => 10
  | _ => 5

def bad : Nat → Nat
  | 0 => 16
  | 1 => 6
  | _ => 1

set_option maxHeartbeats 2400000 in
private theorem countCheck : ∀ a b c : Bool, ∀ i : A,
    let q := bits a b c
    q i = false → hits q i true = good (pop q) ∧ hits q i false = bad (pop q) := by
  decide

theorem conditional_weights (q : M) (i : A) (empty : q i = false) :
    hits q i true = good (pop q) ∧ hits q i false = bad (pop q) := by
  have h := countCheck (q 0) (q 1) (q 2) i
  rw [eta] at h
  exact h empty

/-- A new test after any number of failures preserves the conditional mean. -/
theorem martingale {v u : Values} (mean : Mean v u) (q : M) (i : A)
    (empty : q i = false) :
    ((hits q i true : Int) + hits q i false) * u.get (pop q) =
      hits q i true * v.get (pop q) + hits q i false * u.get (pop q + 1) := by
  obtain ⟨live, blocked⟩ := conditional_weights q i empty
  rw [live, blocked]
  have cap := pop_le (fill q i)
  have size := pop_fill q i
  rw [empty] at size
  have cases : pop q = 0 ∨ pop q = 1 ∨ pop q = 2 := by
    simp only [Bool.toNat_false] at size
    omega
  obtain ⟨h₀,h₁,h₂,h₃⟩ := mean
  rcases cases with h|h|h <;> rw [h] <;> simp [good, bad, Values.get] <;> omega

/-- Signed expectation with the common denominator 32 omitted. -/
def total (f : M → Int) := (law.worlds.map fun x => (law.weight x : Int) * f x).sum

def result (v u : Values) (tried x : M) : Int :=
  let k := pop (fun j => tried j && !x j)
  if k = pop tried then u.get k else v.get k

def row (v u : Values) : Nat → Int
  | 0 | 1 => 32*u.a
  | 2 => 6*v.a + 20*v.b + 5*v.c + v.d
  | _ => v.a + 15*v.b + 15*v.c + v.d

set_option maxHeartbeats 2400000 in
theorem fresh {v u : Values} (mean : Mean v u) (tried : M) :
    total (result v u tried) = row v u (pop tried) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := mean
  rw [← eta tried]
  cases tried 0 <;> cases tried 1 <;> cases tried 2 <;>
    simp [total, result, row, Values.get, law, bits, pop, List.finRange_succ,
      List.countP_cons] <;> omega

/-- Potential evaluated directly on the slot ledger. -/
def continuation (v u : Values) (s : State 3) (i : A) (x : M) : Int :=
  let t := slot s ⟨i,x⟩
  if t.delivered = s.delivered then u.get (pop t.q) else v.get (pop t.q)

def exposed (s : State 3) (i : A) :=
  pop s.q + if s.old = i ∧ s.q i = false then 1 else 0

theorem slot_tests (s : State 3) (i : A) (x : M) :
    pop (admitted s ⟨i,x⟩) = exposed s i := by
  by_cases h : s.old = i
  · have eq := pop_fill s.q i
    cases hi : s.q i <;> simp [admitted, exposed, h, hi] at eq ⊢ <;> omega
  · simp [admitted, exposed, h]

/-- On a change there is no new admission, but each resident is tested. -/
theorem fresh_slot {v u : Values} (mean : Mean v u) (s : State 3) (i : A) :
    total (continuation v u s i) = row v u (exposed s i) := by
  let t := admitted s ⟨i, fun _ => false⟩
  have h : continuation v u s i = result v u t := by
    funext x
    have split := pop_split t x
    change (if s.delivered + pop (fun j => t j && x j) = s.delivered
      then u.get (pop (fun j => t j && !x j))
      else v.get (pop (fun j => t j && !x j))) = _
    unfold result
    dsimp only
    split <;> split <;> first | rfl | omega
  rw [h, fresh mean, slot_tests]

structure Draw (v : Values) (m₁ m₂ : Int) : Prop where
  pair : 32*m₁ = 6*v.a + 20*v.b + 5*v.c + v.d
  all : 32*m₂ = v.a + 15*v.b + 15*v.c + v.d

theorem increments {v u : Values} {m₁ m₂ : Int}
    (avg : Mean v u) (draw : Draw v m₁ m₂) :
    32*(m₁-u.a) = 10*(v.b-v.a) ∧
    32*(m₂-m₁) = 5*(v.b-v.a) + 10*(v.c-v.b) := by
  obtain ⟨a,_,_,_⟩ := avg
  obtain ⟨b,c⟩ := draw
  omega

/-- Signed slope inputs. A unit of time or cost is represented by H. -/
structure Slopes (v u w : Values) (m₁ m₂ H L : Int) : Prop where
  zero : w.a + v.a = -L + u.a
  one : w.b + v.b = H - L + m₁
  two : w.c + v.c = 2*H - L + m₂
  three : w.d + v.d = 3*H + m₂

theorem gaps {v u w : Values} {m₁ m₂ H L : Int}
    (avg : Mean v u) (draw : Draw v m₁ m₂)
    (eq : Slopes v u w m₁ m₂ H L) :
    32*(w.b-w.a) = 32*H - 22*(v.b-v.a) ∧
    32*(w.c-w.b) = 32*H + 5*(v.b-v.a) - 22*(v.c-v.b) ∧
    w.d-w.c = H + L - (v.d-v.c) := by
  obtain ⟨a,b⟩ := increments avg draw
  obtain ⟨e,f,g,h⟩ := eq
  omega

/-- Linear identities for the initial slope and for postponing a test
after one or two failures. U and its slope use the same averaging rows. -/
theorem residuals {v u w z : Values} {m₁ m₂ H L : Int}
    (avg : Mean v u) (rate : Mean w z)
    (eq : Slopes v u w m₁ m₂ H L) :
    32*z.a = 23*H - 31*L + 16*(m₁-u.a) + 6*(m₂-m₁) ∧
    H + u.a - u.b - z.b = H - L - 2*z.a ∧
    6*(2*H + m₁ - u.c - z.c) = 5*L - H - 6*(m₂-m₁) := by
  obtain ⟨a,b,c,_⟩ := avg
  obtain ⟨d,e,f,_⟩ := rate
  obtain ⟨p,q,r,s⟩ := eq
  omega

end Routing.RateProbe

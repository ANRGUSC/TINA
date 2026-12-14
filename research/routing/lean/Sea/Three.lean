import Sea.Epoch
import Sea.Renewal

/-!
# A three-slot certificate computed from the packet transitions

There are eight masks and 24 queue/installed-route pairs. Finite checks
below concern just one epoch and its immediate repeat. The horizon and
the history-dependent controller are universally quantified.
-/
namespace Routing.Three

open Epoch Decision Renewal

abbrev M := Mask 3
abbrev A := Fin 3

def bits (a b c : Bool) : M := fun i => if i = 0 then a else if i = 1 then b else c

theorem eta (x : M) : bits (x 0) (x 1) (x 2) = x := by
  funext i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

def law : Law M where
  worlds := [bits false false false, bits true false false, bits false true false,
    bits true true false, bits false false true, bits true false true,
    bits false true true, bits true true true]
  weight x := if x 0 = x 1 ∧ x 1 = x 2 then 1 else 5

theorem mass : law.mass = 32 := by decide

def choose (b : A) (q : M) : A :=
  if !q b then b else if !q 0 then 0 else if !q 1 then 1 else if !q 2 then 2 else b

def tick (s : State 3) (x : M) := slot s ⟨choose s.old s.q, x⟩

/-- Start a fresh ledger, retaining the queue vector and installed route. -/
def three (b : A) (q x : M) :=
  tick (tick (tick {old := b, q := q} x) x) x

def W (s : State 3) (x : M) := (!x s.old).toNat
def U (q x : M) := if pop x = 0 then 3 - pop q else 0
def base (x : M) := if pop x = 0 then 3 else 0
def cost (b : A) (q x : M) := (three b q x).loss + W (three b q x) x

set_option maxHeartbeats 2400000 in
private theorem check_repeat :
    ∀ i : A, ∀ a b c d e f : Bool,
    let x := bits d e f
    let t := three i (bits a b c) x
    (t.q t.old).toNat ≤ W t x ∧ cost t.old t.q x ≤ W t x + base x := by
  decide

theorem repeat_bound (i : A) (q x : M) :
    let t := three i q x
    (t.q t.old).toNat ≤ W t x ∧ cost t.old t.q x ≤ W t x + base x := by
  have h := check_repeat i (q 0) (q 1) (q 2) (x 0) (x 1) (x 2)
  rw [eta, eta] at h
  exact h

set_option maxHeartbeats 2400000 in
private theorem check_draw :
    ∀ i : A, ∀ a b c : Bool, let q := bits a b c
    law.total (cost i q) ≤ 22 + 32 * (q i).toNat := by
  decide

theorem draw_bound (i : A) (q : M) : law.total (cost i q) ≤ 22 + 32 * (q i).toNat := by
  have h := check_draw i (q 0) (q 1) (q 2)
  rw [eta] at h
  exact h


/-- Only misses on *nonempty* masks are charged to a fresh action. -/
def miss (i : A) (x : M) := if pop x = 0 then 0 else 2 * (!x i).toNat
def unavoidable (x : M) := if pop x = 0 then 0 else (!x 0).toNat

theorem miss_total : ∀ i : A, law.total (miss i) = 30 := by decide
theorem first_total : law.total unavoidable = 15 := by decide

private theorem zero_mask (x : M) (h : pop x = 0) : x = fun _ => false := by
  funext i
  cases hx : x i
  · rfl
  · have := (pop_pos x).mpr ⟨i,hx⟩
    omega

theorem held_bounds (b i : A) (q x : M) :
    base x + U (residue q i x) x ≤ charge 3 q b i x + U q x ∧
    miss i x + U (residue q i x) x ≤ charge 3 q b i x := by
  by_cases h : pop x = 0
  · rw [zero_mask x h]
    have e := charge_empty (by decide : 2 ≤ 3) q b i
    have h₁ := pop_le q
    have h₂ := pop_le (residue q i fun _ => false)
    simp only [base, U, miss, pop_zero, if_true]
    omega
  · simp only [U, base, miss, h, if_false]
    have := charge_lower 3 q b i x
    omega

theorem held_first (i : A) (x : M) :
    unavoidable x + U (residue (fun _ => false) i x) x ≤
    charge 3 (fun _ => false) 0 i x := by
  have h := (held_bounds 0 i (fun _ => false) x).2
  by_cases e : pop x = 0
  · simpa [miss, unavoidable, e] using h
  · by_cases hi : 0 = i
    · subst i
      simp [miss, unavoidable, e, U] at *
      omega
    · cases h₁ : x i <;> cases h₂ : x 0 <;> simp [U, unavoidable, e, charge, hi, h₁, h₂]

/-- A finite-state sender can carry both queues and additional memory.
The three bounds are all that the arbitrary-horizon argument uses. -/
structure Sender (H : Type) where
  start : H
  next : H → M → H
  drop : H → M → Nat
  credit : H → M → Nat

namespace Sender

variable {H : Type} (g : Sender H)

def adjusted (h : H) (x : M) := g.drop h x + g.credit h x

structure Checked : Prop where
  same : ∀ h x, g.adjusted (g.next h x) x ≤ g.credit h x + base x
  fresh : ∀ h x, law.total (g.adjusted (g.next h x)) ≤ 22 + 32 * g.credit h x
  first : law.total (g.adjusted g.start) ≤ 22

/-- Store the input of the previous epoch. Replaying it produces a
reachable post-state for the copy bound without an extra invariant. -/
structure Pair (H : Type) where
  last : M
  held : A
  queues : M
  input : H

def after (s : Pair H) := g.next s.input s.last

def joint : Process (Pair H) A M where
  law := law
  old := Pair.last
  step s i x := ⟨x, i, residue s.queues i x, g.after s⟩
  remote s i x := charge 3 s.queues s.held i x
  localCost s _ x := g.drop (g.after s) x
  start i x := ⟨x, i, residue (fun _ => false) i x, g.start⟩
  firstR i x := charge 3 (fun _ => false) 0 i x
  firstG _ x := g.drop g.start x

theorem faithful : Faithful g.joint := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

def V (s : Pair H) := g.credit s.input s.last + U s.queues s.last

variable {g} (ok : g.Checked)
include ok

theorem copy (s : Pair H) (i : A) :
    g.joint.localCost s i s.last + g.V (g.joint.step s i s.last) ≤
    g.joint.remote s i s.last + g.V s := by
  have l := ok.same s.input s.last
  have d := (held_bounds s.held i s.queues s.last).1
  unfold adjusted at l
  simp only [V, joint, after]
  omega

theorem fresh (s : Pair H) (i : A) :
    law.total (fun x => g.joint.localCost s i x + g.V (g.joint.step s i x)) + 8 ≤
    law.total (g.joint.remote s i) + law.mass * g.V s := by
  have l : law.total (g.adjusted (g.after s)) ≤ 22 + 32 * g.credit s.input s.last :=
    ok.fresh s.input s.last
  have d := law.total_le (fun x _ => (held_bounds s.held i s.queues x).2)
  rw [Law.total_add, miss_total] at d
  rw [mass]
  change law.total (fun x => g.drop (g.after s) x +
    (g.credit (g.after s) x + U (residue s.queues i x) x)) + 8 ≤
    law.total (charge 3 s.queues s.held i) + 32 * g.V s
  unfold adjusted at l
  simp only [← Nat.add_assoc, Law.total_add, V] at l ⊢
  omega

private theorem initial_upper (α : M → A) (f : M → Nat) (k : Nat)
    (h : ∀ x, f x + U (residue (fun _ => false) (α x) x) x ≤ g.joint.firstR (α x) x)
    (e : law.total f = k) :
    law.total (fun x => g.joint.firstG (α x) x + g.V (g.joint.start (α x) x)) + k ≤
    law.total (fun x => g.joint.firstR (α x) x) + 22 := by
  have d := law.total_le (fun x _ => h x)
  rw [Law.total_add, e] at d
  have l := ok.first
  change law.total (fun x => g.drop g.start x +
    (g.credit g.start x + U (residue (fun _ => false) (α x) x) x)) + k ≤ _
  unfold adjusted at l
  simp only [← Nat.add_assoc, Law.total_add] at l ⊢
  omega

theorem blind (i : A) :
    g.joint.law.total (fun x => g.joint.firstG i x + g.V (g.joint.start i x)) + 15 ≤
    g.joint.law.total (g.joint.firstR i) + 7 := by
  have h := initial_upper ok (fun _ => i) (miss i) 30
    (fun x => (held_bounds 0 i (fun _ => false) x).2) (miss_total i)
  change law.total (fun x => g.joint.firstG i x + g.V (g.joint.start i x)) + 15 ≤
    law.total (fun x => g.joint.firstR i x) + 7
  dsimp only at h
  omega

theorem certificate : Certificate g.joint g.V 8 7 where
  copy := copy ok
  redraw := fresh ok
  initial α := by
    have h := initial_upper ok α unavoidable 15 (fun x => held_first (α x) x) first_total
    change law.total (fun x => g.joint.firstG (α x) x + g.V (g.joint.start (α x) x)) ≤
      law.total (fun x => g.joint.firstR (α x) x) + 7
    omega

end Sender

def fixed : Sender (A × M) where
  start := (0, fun _ => false)
  next h x := let t := three h.1 h.2 x; (t.old, t.q)
  drop h x := (three h.1 h.2 x).loss
  credit h x := W (three h.1 h.2 x) x

theorem fixed_checked : fixed.Checked where
  same h x := (repeat_bound h.1 h.2 x).2
  fresh h x := by
    let t := three h.1 h.2 x
    have hw : (t.q t.old).toNat ≤ W t x := (repeat_bound h.1 h.2 x).1
    exact Nat.le_trans (draw_bound t.old t.q) (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _)
  first := by decide

end Routing.Three

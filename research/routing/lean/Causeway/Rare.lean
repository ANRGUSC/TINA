import Hybrid.RareStandby
import Sea.Frozen
import Sea.Recency
import Sea.RareLocal

/-!
# Numerical controls for the rare-redraw calculation

All held charges use the three-slot packet evolution. The queue control
in the short conditional test uses physical recency transitions. The two
finite-horizon sign checks supply the independently computed held totals
and evaluate the exact queue recurrence.
-/

namespace Routing.Rare

open Epoch Three

/-- The frozen optimum gap is five in units of 1/32, from three epochs on. -/
theorem frozen_gap (E : Nat) (h : 3 ≤ E) :
    (∀ π : Frozen.Plan, (∀ m, (π m).length = E) →
      12 + 3*E ≤ Frozen.heldLoss 3 π) ∧
    (∃ π : Frozen.Plan, (∀ m, (π m).length = E) ∧ Frozen.heldLoss 3 π = 12 + 3*E) ∧
    (∀ π : Frozen.Policy, 17 + 3*E ≤ Frozen.queueLoss (3*E) π) ∧
    Frozen.queueLoss (3*E) Frozen.greedy = 17 + 3*E := by
  have r := Frozen.held_optimum (by decide : 2 ≤ 3) (show 0 < E by omega)
  have q := Frozen.queue_optimum (3*E)
  have e := Frozen.frozen_gap (show 2 ≤ E by omega)
  have er : 15 + (3*E - min 3 E) = 12 + 3*E := by omega
  have eq : Frozen.queueValue (3*E) = 17 + 3*E := by omega
  dsimp only at r
  rw [er] at r
  rw [eq] at q
  exact ⟨r.1,r.2,q⟩

def dead : M := bits false false false

def carry (n : Nat) :=
  frozen 3 (start 0) dead ([0,1,2,0,1,2].take n)

theorem repeated_dead :
    ((List.range 7).map fun n => (carry n).loss) = [0,2,4,6,9,12,15] ∧
    pop (carry 3).q = 3 ∧ pop (carry 6).q = 3 ∧
    ∀ i : A, let m := bits true false false
      (block 3 (RareStandby.full i) ⟨0,m⟩).loss = 1 ∧
      (block 3 (RareStandby.full i) ⟨2,m⟩).loss = 3 := by decide +kernel

/-- The first two letters are already fixed before each next letter.
A single cheap triple need not be repeatable at every date. -/
theorem standby :
    RareStandby.price 0 1 2 = 91 ∧ RareStandby.price 2 2 2 = 102 ∧
    (∀ n : Nat, RareStandby.total 2 2 (List.replicate n 2) = 102 * (n : Int)) ∧
    (∀ x y : A, ∀ w, RareStandby.finish x y w = (x,y) →
      102 * (w.length : Int) ≤ RareStandby.total x y w) := by
  refine ⟨by decide, by decide, fun n => (RareStandby.all_C n).2, ?_⟩
  intro x y w cycle
  have := RareStandby.cycle x y w cycle
  omega

/-- The isolated mask was redrawn with A bad and then copied twice. -/
def conditional (f : M → Nat) := law.total fun m => if m 0 then 0 else f m

def held (m : M) (y z : A) := (frozen 3 (start 0) m [0,y,z]).loss

/-- Only the B bit distinguishes last decisions with the mixed calendar. -/
def mixed (y no yes : A) := conditional fun m => held m y (if m 1 then yes else no)

def unit (m : M) :=
  if m 1 then held m 1 1 else if m 2 then held m 2 2 else held m 1 2

def queue (m : M) :=
  let g := Recency.rule
  let s := g.next g.start m
  g.drop g.start m + g.drop s m + g.drop (g.next s m) m

theorem conditional_values :
    conditional (fun _ => 1) = 16 ∧ mixed 1 2 1 = 61 ∧ conditional unit = 51 ∧
    conditional queue = 26 := by decide +kernel

theorem mixed_minimum : ∀ y no yes : A, 61 ≤ mixed y no yes := by decide +kernel

/-- With unit ages both later commands may use every bit of the new mask. -/
theorem unit_minimum (Y Z : M → A) :
    51 ≤ conditional (fun m => held m (Y m) (Z m)) := by
  rw [← conditional_values.2.2.1]
  apply law.total_le
  intro m _
  have check : ∀ b c : Bool, ∀ y z : A,
      unit (bits false b c) ≤ held (bits false b c) y z := by decide +kernel
  cases ha : m 0 with
  | true => simp
  | false =>
    have hm : bits false (m 1) (m 2) = m := by rw [← ha, eta]
    have cmp := check (m 1) (m 2) (Y m) (Z m)
    rwa [hm] at cmp

theorem conditional_gaps :
    mixed 1 2 1 = conditional queue + 35 ∧
    conditional unit = conditional queue + 25 ∧
    mixed 1 2 1 = conditional unit + 10 := by
  obtain ⟨_,a,b,c⟩ := conditional_values
  omega

/-- At E = n+2, use r = 1/(8*E). Restore the dead-time baseline. -/
def queueFraction (n : Nat) : Int × Int :=
  let c := 8*(n+2)-1
  let d := RareLocal.scale c 1
  (RareLocal.loss c 1 n + 3 * ((n : Int)+2) * d^(n+1), 32*d^(n+1))

theorem exact_queue :
    queueFraction 1 = (16102364,18874368) ∧
    queueFraction 2 = (32728405900,34359738368) := by decide +kernel

/-- The held fractions here are inputs. The recurrence supplies the
other operand and the denominators are matched exactly. -/
theorem signed_controls :
    89060441849856 = 4718592 * (queueFraction 1).2 ∧
    75979914524681 - 4718592 * (queueFraction 1).1 = -571426807 ∧
    576460752303423488 = 16777216 * (queueFraction 2).2 ∧
    550935909766463093 - 16777216 * (queueFraction 2).1 = 1844374646488693 := by
  rw [exact_queue.1, exact_queue.2]
  decide

end Routing.Rare

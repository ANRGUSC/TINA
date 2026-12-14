import Sea.RateProbe

/-!
# Paying for an omitted first-slot test

All costs, price gaps and slopes use a common positive integer scale H.
The replay below uses Epoch.slot. It compares the same observation policy
on the two-live copy and the singleton redraw up to its first return.
-/
namespace Routing.PairPrice

open Epoch Three RateProbe

structure Bounds (H L X Z : Int) : Prop where
  unit : 0 < H
  lower : 0 ≤ X
  upper : 11*X ≤ 16*H
  order : X ≤ Z
  ratio : 22*Z ≤ 27*X
  start : 32*31*L ≥ 32*23*H + 16*(10*X) + 6*(5*X+10*Z)
  wait : 32*15*L ≥ 32*7*H + 16*(10*X) + 6*(5*X+10*Z)

variable {H L X Z D₁ D₂ : Int}

theorem gap_bounds (b : Bounds H L X Z)
    (d₁ : 32*D₁ = 10*X) (d₂ : 32*D₂ = 5*X + 10*Z) :
    0 ≤ D₁ ∧ 11*D₁ ≤ 5*H ∧ 3*D₁ ≤ 2*D₂ ∧ 11*D₂ ≤ 19*D₁ ∧
    12*D₂ - 16*D₁ ≤ 4*H ∧ 33*D₂ - 32*D₁ ≤ 14*H := by
  obtain ⟨_,_,_,_,_,_,_⟩ := b
  omega

/-- Two lost admissions cover either saving. With one loss in the
one-resident case use the singleton redraw of mass 5/32 as well. -/
theorem coverage (b : Bounds H L X Z)
    (d₁ : 32*D₁ = 10*X) (d₂ : 32*D₂ = 5*X + 10*Z) :
    3*D₁ ≤ 2*L ∧ 3*D₂ ≤ 2*L ∧ 96*D₁ ≤ 32*L + 15*Z := by
  obtain ⟨_,_,_,_,_,_⟩ := gap_bounds b d₁ d₂
  obtain ⟨_,_,_,_,_,_,_⟩ := b
  omega

theorem signs (b : Bounds H L X Z)
    (d₁ : 32*D₁ = 10*X) (d₂ : 32*D₂ = 5*X + 10*Z) :
    23*H - 31*L + 16*D₁ + 6*D₂ ≤ 0 ∧
    7*H - 15*L + 16*D₁ + 6*D₂ ≤ 0 ∧ 0 ≤ 5*L - H - 6*D₂ := by
  have h := (gap_bounds b d₁ d₂).2.2.2.2.1
  have u := b.start
  have w := b.wait
  omega

/-- The three waiting inequalities follow from the same price bounds. -/
theorem waiting {v u w z : Values} {m₁ m₂ : Int}
    (avg : Mean v u) (rate : Mean w z) (draw : Draw v m₁ m₂)
    (eq : Slopes v u w m₁ m₂ H L)
    (b : Bounds H L (v.b - v.a) (v.c - v.b)) :
    z.a ≤ 0 ∧ u.b + z.b ≤ H + u.a ∧ u.c + z.c ≤ 2*H + m₁ := by
  obtain ⟨a,t⟩ := increments avg draw
  obtain ⟨p,q,r⟩ := signs b a t
  obtain ⟨e,f,g⟩ := residuals avg rate eq
  clear a t
  omega

/-- At the stationary gaps, a single lost admission alone is insufficient. -/
theorem one_miss_short :
    Bounds 1815 2297 2640 3240 ∧ 32*(825 : Int) = 10*2640 ∧
    2297 < 3*(825 : Int) := by
  exact ⟨by constructor <;> decide, by decide, by decide⟩

def both (i j : A) : M := fun k => decide (k = i ∨ k = j)
def only (j : A) : M := fun k => decide (k = j)
def blocked (x : M) : M := fun k => !x k

theorem singleton : ∀ i j : A, i ≠ j →
    law.weight (only j) = 5 ∧ pop (blocked (both i j)) = 1 ∧
    pop (blocked (only j)) = 2 := by decide

def update (q : M) (old a : A) (x : M) : M :=
  (slot {old := old, q := q} ⟨a,x⟩).q

set_option maxHeartbeats 1600000 in
private theorem slot_check : ∀ i j old a k : A, i ≠ j →
    let q := blocked (both i j)
    update q old a (both i j) k = q k ∧
    update q old a (only j) k =
      (if old = i ∧ a = i then blocked (only j) else q) k := by
  decide

theorem one_step {i j : A} (ne : i ≠ j) (old a : A) :
    let q := blocked (both i j)
    update q old a (both i j) = q ∧
    update q old a (only j) =
      (if old = i ∧ a = i then blocked (only j) else q) :=
  ⟨funext fun k => (slot_check i j old a k ne).1,
   funext fun k => (slot_check i j old a k ne).2⟩

abbrev History := List (A × M)

/-- Stop at a stay on i. Record commands and queues in reverse order up
to this test, then the test outcome separately if it takes place. -/
def listen (choose : History → A) (i : A) (x : M) :
    Nat → A → M → History → History × Option M
  | 0, _, _, h => (h, none)
  | n+1, old, q, h =>
    let a := choose h
    let u := update q old a x
    if old = i ∧ a = i then (h, some u)
    else listen choose i x n a u ((a,u) :: h)

/-- The trajectories have identical feedback up to the first test of i.
That test adds one failed resident exactly on the singleton trajectory. -/
theorem same_history (choose : History → A) {i j : A} (ne : i ≠ j)
    (n : Nat) (old : A) (h : History) :
    let q := blocked (both i j)
    let p := listen choose i (both i j) n old q h
    let s := listen choose i (only j) n old q h
    p.1 = s.1 ∧ ((p.2 = none ∧ s.2 = none) ∨
      (p.2 = some q ∧ s.2 = some (blocked (only j)))) := by
  induction n generalizing old h with
  | zero => exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨same,diff⟩ := one_step ne old (choose h)
    by_cases hit : old = i ∧ choose h = i
    · simp only [listen, same, diff, if_pos hit]
      simp
    · simp only [listen, same, diff, if_neg hit]
      apply ih

/-- Slot indices start at zero. The exclusive end of the segment also
represents the absence of any later return. -/
structure Segment where
  left : A
  right : A
  served : Nat → Option A
  stop : Nat → Nat
  limit : Nat

structure Mark (s : Segment) (b : Nat) : Prop where
  room : b + 1 < s.limit
  skipped : s.served b = none
  change : (s.served (b-1) = some s.left ∧ s.served (b+1) = some s.right) ∨
           (s.served (b-1) = some s.right ∧ s.served (b+1) = some s.left)
  bounds : b ≤ s.stop b ∧ s.stop b ≤ s.limit
  first : ∀ a, b < a → a < s.limit → s.served a = s.served (b-1) → s.stop b ≤ a

/-- At the next marked change, either the previous or following admission
uses the original lane. -/
theorem deadline {s : Segment} {b c : Nat} (mb : Mark s b) (mc : Mark s c)
    (apart : b + 3 ≤ c) : s.stop b ≤ c + 1 ∧ s.stop b < s.limit := by
  have bound := mc.room
  have hl := mb.first (c-1) (by omega) (by omega)
  have hr := mb.first (c+1) (by omega) bound
  rcases mb.change with ⟨be,_⟩ | ⟨be,_⟩ <;>
    rcases mc.change with ⟨cl,cr⟩ | ⟨cl,cr⟩
  · have := hl (cl.trans be.symm)
    omega
  · have := hr (cr.trans be.symm)
    omega
  · have := hr (cr.trans be.symm)
    omega
  · have := hl (cl.trans be.symm)
    omega

/-- The total displacement for moving a Lipschitz price back to its mark.
At most one slot of overlap is needed per mark. -/
theorem span (s : Segment) (l : List Nat) (marks : ∀ b ∈ l, Mark s b)
    (space : l.Pairwise (fun b c => b + 3 ≤ c))
    (a : Nat) (lower : ∀ b ∈ l, a ≤ b) :
    (l.map (fun b => s.stop b - b)).sum ≤ s.limit - a + l.length := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    obtain ⟨sb,sl⟩ := List.pairwise_cons.mp space
    obtain ⟨mb,ml⟩ := List.forall_mem_cons.mp marks
    have ab := lower b (by simp)
    have h := ih ml sl (s.stop b - 1) fun c hc => by
      have := deadline mb (ml c hc) (sb c hc)
      omega
    have bd := mb.bounds
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

end Routing.PairPrice

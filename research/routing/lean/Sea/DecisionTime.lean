import Sea.DecisionPaths

/-!
# Pricing an arc at its actual use time

A fixed duration for each arc determines the time of the next traversal.
The cost of that traversal can be an arbitrary function of the world and
the resulting time, including correlated future conditions. The route is
committed before departure. Waiting can be modeled by an explicit loop.
-/

namespace Routing.Decision

variable {V E W O : Type} {G : V → E → V → Prop} {s t : V}

def timedLength (duration : Price V E) (f : Nat → Price V E) :
    {s t : V} → Nat → Walk G s t → Nat
  | _, _, _, .stop _ => 0
  | u, _, k, .hop (v := v) e _ q =>
    f k u e v + timedLength duration f (k + duration u e v) q

def timedCost (G : V → E → V → Prop) (s t : V) (duration : Price V E)
    (C : W → Nat → Price V E) (start : Nat) (w : W) (p : Walk G s t) : Nat :=
  timedLength duration (C w) start p

variable [DecidableEq O] (P : Law W) (obs : W → O)
    (duration : Price V E) (C : W → Nat → Price V E)

/-- The same physical arc may receive different prices on competing walks. -/
theorem Law.timed_score (x : O) (start : Nat) (p : Walk G s t) :
    P.score obs (timedCost G s t duration C start) x p =
      timedLength duration (fun k => P.posterior obs (fun w => C w k) x) start p := by
  induction p generalizing start with
  | stop => exact ((P.fiber obs x).total_zero_iff _).mpr (fun _ _ => rfl)
  | @hop u v t e _ q ih =>
    simp only [score, timedCost, timedLength, posterior] at ih ⊢
    rw [Law.total_add, ih]

theorem Law.timed_shortest_iff [Nonempty (Walk G s t)] (start : Nat) (π : O → Walk G s t) :
    P.risk obs (timedCost G s t duration C start) π =
      P.value obs (timedCost G s t duration C start) ↔
    ∀ x ∈ (P.classes obs).worlds, ∀ q : Walk G s t,
      let f := fun k => P.posterior obs (fun w => C w k) x
      timedLength duration f start (π x) ≤ timedLength duration f start q := by
  simp only [P.optimal_iff, P.timed_score]

end Routing.Decision

/-! ## Detouring to reach the same exit one slot later -/

namespace Routing.Decision.Detour

inductive Edge : Nat → Unit → Nat → Prop where
  | direct : Edge 0 () 2
  | via : Edge 0 () 1
  | next : Edge 1 () 2
  | exit : Edge 2 () 3

abbrev Route := Walk Edge 0 3

def early : Route := .hop () .direct (.hop () .exit (.stop 3))
def late : Route := .hop () .via (.hop () .next (.hop () .exit (.stop 3)))

instance : Nonempty Route := ⟨early⟩

private theorem routes (p : Route) : p ∈ [early, late] := by
  have end3 (r : Walk Edge 3 3) : r = .stop 3 := by
    cases r with
    | stop => rfl
    | hop _ he _ => cases he
  have end2 (r : Walk Edge 2 3) : r = .hop () .exit (.stop 3) := by
    cases r with
    | hop _ he q => cases he; rw [end3 q]
  cases p with
  | hop _ he q =>
    cases he with
    | direct => rw [end2 q]; exact List.mem_cons_self
    | via =>
      cases q with
      | hop _ hn r =>
        cases hn
        rw [end2 r]
        exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Blockage now, one slot later and two slots later. The last measurement,
one slot before departure, indicated blockage. The sign flips with probability
3/4 at each step. The eight traces have total weight 64. -/
abbrev Trace := Bool × Bool × Bool

def stepWeight (a b : Bool) : Nat := if a = b then 1 else 3

def law : Law Trace :=
  ⟨[(false,false,false), (false,false,true), (false,true,false), (false,true,true),
    (true,false,false), (true,false,true), (true,true,false), (true,true,true)],
   fun w => stepWeight true w.1 * stepWeight w.1 w.2.1 * stepWeight w.2.1 w.2.2⟩

def blocked (w : Trace) : Nat → Bool
  | 0 => w.1
  | 1 => w.2.1
  | _ => w.2.2

def toll (w : Trace) (k : Nat) : Price Nat Unit :=
  fun u _ _ => if u = 2 ∧ blocked w k then 17 else 1

def cost : Trace → Route → Nat := timedCost Edge 0 3 (fun _ _ _ => 1) toll 0

def old : Trace → Unit := fun _ => ()

/-- The actual traversal times reverse the ordering from a common snapshot.
All quantities are numerators with denominator 64. -/
theorem reversal :
    law.mass = 64 ∧
    law.risk old (travel Edge 0 3 (fun w => toll w 0)) (fun _ => early) = 384 ∧
    law.risk old (travel Edge 0 3 (fun w => toll w 0)) (fun _ => late) = 448 ∧
    law.risk old cost (fun _ => early) = 768 ∧
    law.risk old cost (fun _ => late) = 640 := by
  decide

/-- For the timed objective, the detour is optimal given the old report.
One fresh bit at departure reduces the minimum from 10 to 33/4.
Full hindsight attains 159/32. -/
theorem values :
    law.value old cost = 640 ∧ law.value Prod.fst cost = 528 ∧ law.value id cost = 318 := by
  rw [← law.finite_attain old cost early [late] routes,
      ← law.finite_attain Prod.fst cost early [late] routes,
      ← law.finite_attain id cost early [late] routes]
  exact ⟨rfl, rfl, rfl⟩

end Routing.Decision.Detour

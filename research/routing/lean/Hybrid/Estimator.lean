import Causeway.Burst

/-!
An explicit specialization in which response time is a *result*.
Equal downstream backlogs and rates, one failed link and one perfect link.
Costs in tenths. Both controllers learn from every attempted packet.
A failure gives one attempt and a penalty observation of 5, not five attempts.
The controlled estimator and final forced drain are modeling choices.
-/
namespace Routing.Estimator

open Slot

inductive Rule where
  | pressure
  | tree (margin : Nat)

def smooth (old sample : Nat) : Nat := (9*old + sample)/10

/-- A is the incumbent. Once B wins its estimate can only improve during
this outage, so there is no benefit from returning to A. -/
def choose : Rule → Nat → Nat → Nat → Slot
  | .pressure, q, a, b =>
    if 10*q ≤ 2*min a b then idle else if a ≤ b then fail else hit
  | .tree margin, _, a, b =>
    if b < a ∧ b+margin ≤ a then hit else fail

/-- State immediately before the offer, with current estimates for A and B. -/
def loop (rule : Rule) (k : Nat) : Nat → Nat → Nat → Nat → List Slot
  | 0, _, _, _ => []
  | n+1, q, a, b =>
    let u := min (k+1) (q+1)
    match choose rule u a b with
    | idle => idle :: loop rule k n u a b
    | fail => fail :: loop rule k n u (smooth a 50) b
    | hit => hit :: loop rule k n (u-1) a (smooth b 10)

def trace (rule : Rule) (k n : Nat) := loop rule k n 0 10 12

/-- This controller's internal queue update matches the independent counter. -/
theorem consistent (k : Nat) (s : State) (x : Slot) (h : s.queued ≤ k+1) :
    (step k s x).queued =
      min (k+1) (s.queued+1) - (if x = hit then 1 else 0) := by
  cases x <;> simp only [step, enqueue] <;> split <;> simp <;> omega

theorem pressure_tail (k n q b : Nat) (hk : 2 ≤ k) (hq : 2 ≤ q) (hb : b ≤ 12) :
    loop .pressure k n q 14 b = List.replicate n hit := by
  induction n generalizing q b with
  | zero => rfl
  | succ n ih =>
    have hc : choose .pressure (min (k+1) (q+1)) 14 b = hit := by
      simp only [choose]; split
      · omega
      · split <;> first | rfl | omega
    rw [loop, hc, List.replicate_succ]
    exact congrArg (List.cons hit) (ih _ _ (by omega) (by unfold smooth; omega))

theorem tree_tail (k n q a b m : Nat) (h1 : b < a) (h2 : b+m ≤ a) (h3 : 10 ≤ b) :
    loop (.tree m) k n q a b = List.replicate n hit := by
  induction n generalizing q b with
  | zero => rfl
  | succ n ih =>
    have hc : choose (.tree m) (min (k+1) (q+1)) a b = hit := by
      simp [choose,h1,h2]
    rw [loop, hc, List.replicate_succ]
    exact congrArg (List.cons hit) (ih _ _ (by unfold smooth; omega)
      (by unfold smooth; omega) (by unfold smooth; omega))

theorem pressure_trace (k n : Nat) (hk : 2 ≤ k) :
    trace .pressure k (n+3) = [idle,idle,fail] ++ List.replicate n hit := by
  have m1 : min (k+1) (0+1) = 1 := by omega
  have m2 : min (k+1) (1+1) = 2 := by omega
  have m3 : min (k+1) (2+1) = 3 := by omega
  unfold trace
  rw [loop, m1]
  change idle :: loop .pressure k (n+2) 1 10 12 = _
  rw [loop, m2]
  change idle :: idle :: loop .pressure k (n+1) 2 10 12 = _
  rw [loop, m3]
  change idle :: idle :: fail :: loop .pressure k n 3 14 12 = _
  rw [pressure_tail _ _ _ _ hk (by decide) (by decide)]
  rfl

/-- A's estimate in tenths follows 10,14,17,20,23,25,27. At 27 the
alternative beats it by the 15 tenths required. -/
theorem tree_trace (k n : Nat) :
    trace (.tree 15) k (n+6) = List.replicate 6 fail ++ List.replicate n hit := by
  let f := fun q => min (k+1) (q+1)
  change List.replicate 6 fail ++ loop (.tree 15) k n (f (f (f (f (f (f 0)))))) 27 12 = _
  rw [tree_tail _ _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem no_margin_trace (k n : Nat) :
    trace (.tree 0) k (n+1) = fail :: List.replicate n hit := by
  change fail :: loop (.tree 0) k n (min (k+1) 1) 14 12 = _
  rw [tree_tail _ _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem pressure_counts (k r : Nat) (hk : 2 ≤ k) :
    drops k (trace .pressure k (r+4)) = 3-k ∧
    failures (trace .pressure k (r+4)) = 1 := by
  rw [pressure_trace k (r+1) hk, Burst.last_copy hit, ← List.append_assoc,
      drops_last, misses_append, failures_append, failures_append, (Burst.hits r).1,
      (Burst.hits r).2]
  simp [misses,failures]

/-- For L≥7 and physical K≥3 the pressure rule always saves attempts per
delivery. It also lowers drops precisely for K≤6. -/
theorem live_feedback (k r : Nat) (hk : 2 ≤ k) :
    let p := trace .pressure k (r+7)
    let t := trace (.tree 15) k (r+7)
    drops k p = 3-k ∧ drops k t = 6-k ∧
    failures p = 1 ∧ failures t = 6 ∧
    0 < delivered k t ∧ delivered k t ≤ delivered k p ∧
    Burst.cheaper k p t ∧ (drops k p < drops k t ↔ k+1 ≤ 6) := by
  obtain ⟨dp,fp⟩ := pressure_counts k (r+3) hk
  change drops k (trace .pressure k (r+7)) = 3-k at dp
  change failures (trace .pressure k (r+7)) = 1 at fp
  have ht : trace (.tree 15) k (r+7) = Burst.switched 6 r := tree_trace k (r+1)
  have hp : (trace .pressure k (r+7)).length = r+7 := by
    rw [pressure_trace k (r+4) hk]; simp
  have cp := conservation k (trace .pressure k (r+7))
  obtain ⟨dt,yt,at'⟩ := Burst.switched_counts k 6 r
  have ft := accounting k (Burst.switched 6 r)
  dsimp only
  rw [ht]
  exact ⟨dp, dt, fp, by omega, by omega, by omega,
    Burst.ratio_of_counts (by omega) (by omega) (by omega), by omega⟩

/-- At K=3 the very same local feedback, removing only the tree's
switch margin, saves one drop for the tree and reverses the cost ranking. -/
theorem remove_margin (r : Nat) :
    let p := trace .pressure 2 (r+7)
    let t := trace (.tree 0) 2 (r+7)
    drops 2 t < drops 2 p ∧ Burst.cheaper 2 t p := by
  have hp := pressure_counts 2 (r+3) (by decide)
  change drops 2 (trace .pressure 2 (r+7)) = 3-2 ∧ failures (trace .pressure 2 (r+7)) = 1 at hp
  have lp : (trace .pressure 2 (r+7)).length = r+7 := by
    rw [pressure_trace 2 (r+4) (by decide)]; simp
  have t : trace (.tree 0) 2 (r+7) = Burst.switched 1 (r+5) := no_margin_trace 2 (r+6)
  have cp := conservation 2 (trace .pressure 2 (r+7))
  have ap := accounting 2 (trace .pressure 2 (r+7))
  obtain ⟨dt,yt,at'⟩ := Burst.switched_counts 2 1 (r+5)
  dsimp only
  rw [t]
  refine ⟨by omega, ?_⟩
  unfold Burst.cheaper
  rw [at', ap, hp.2, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul,
      Nat.mul_comm (delivered 2 (Burst.switched 1 (r+5)))]
  omega

end Routing.Estimator

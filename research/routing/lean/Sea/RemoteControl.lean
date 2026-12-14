import Sea.ControlCut
import Sea.SwitchBudget

/-!
# Joint effect of propagation delay and reconfiguration dates

The controller can optimize over all of its causal processors. It can also
remember commands. Locking the last decision cannot change admission totals.
The distinction between a held action and a held rule is essential.
-/

namespace Routing.Telemetry

open Forecast

variable {V : Type} {E : Link V} {hub : V} {stamp : Stamps V}
  {lag n : Nat} {p : Strategy}

def Locked (allow : Nat → Bool) (m : Nat) : Prop :=
  ∃ j, 2 ≤ j ∧ j ≤ m ∧ allow j = false

def Delayed (E : Link V) (hub : V) (lag : Nat) (stamp : Stamps V) (m : Nat) : Prop :=
  ∃ j, 2 ≤ j ∧ j ≤ m ∧ Cut E hub lag stamp j 1

/-- A repeat instruction for the last service interval. -/
def repeatEnd (p : Strategy) (n : Nat) : Strategy :=
  fun j u => if j = n+1 then p n (prev u) else p j u

theorem repeat_possible (pos : Positive E) (impl : Implements E hub lag stamp p)
    (live : 0 < n) : Implements E hub lag stamp (repeatEnd p n) := by
  obtain ⟨timing, I, S, encode, run, cmd, causal, issued, rfl⟩ := impl
  refine ⟨timing, I, S, encode, run, fun x j => if j = n+1 then cmd x n else cmd x j,
    causal, ?_, ?_⟩
  · intro x y t eq
    dsimp only
    split
    · exact issued x y n (fun s le => eq s (by omega))
    · exact issued x y t eq
  · funext j u
    by_cases last : j = n+1
    · subst j
      simp only [repeatEnd, strategy, ↓reduceIte, Nat.add_sub_cancel]
      have e := full_trace pos timing causal issued encode n u live (Nat.le_refl n)
      rw [show n-(n-1) = 1 by omega] at e
      exact e.symm
    · simp only [repeatEnd, strategy, last, ↓reduceIte]

theorem repeat_honors (allow : Nat → Bool) (free : ¬ Locked allow n) :
    Follows allow (n+1) (repeatEnd p n) := by
  intro j lo hi no
  have last : j = n+1 := by
    by_cases first : j ≤ n
    · exact False.elim (free ⟨j, lo, first, no⟩)
    omega
  subst j
  intro u b
  simp only [repeatEnd, ↓reduceIte, Nat.add_sub_cancel, Nat.ne_of_lt (Nat.lt_succ_self n)]
  rfl

private theorem preceding (p q : Strategy) (m t : Nat) (w : History)
    (same : ∀ j, t ≤ j → j < t+m → p j = q j) :
    events p m t w = events q m t w := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [events, events, same t (by omega) (by omega), ih (t+1) (fun j a b => same j (by omega) (by omega))]

theorem repeat_drops (s f k n : Nat) (h : History) (p : Strategy) :
    queueMass s f n h (repeatEnd p n) (drops k) = queueMass s f n h p (drops k) := by
  apply tree_congr
  intro w _
  rw [events_last, events_last p, drops_last, drops_last, preceding (repeatEnd p n) p]
  intro j _ hi
  funext u
  simp [repeatEnd, show j ≠ n+1 by omega]

/-- Capacity k+1, burst n+1. A locked date can cause a strict gap
one packet earlier than a missing observation by itself. -/
theorem joint_drops_iff (pos : Positive E) (timing : Timing E hub lag stamp)
    (s f k n : Nat) (hf : 0 < f) (hs : f < s) (h : History) (allow : Nat → Bool) :
    (∀ p : Strategy, Implements E hub lag stamp p → Follows allow (n+1) p →
      queueMass s f n h ack (drops k) < queueMass s f n h p (drops k)) ↔
      (k < n ∧ Locked allow n) ∨ (k+2 ≤ n ∧ Delayed E hub lag stamp n) := by
  constructor
  · intro strict
    have live : k < n := by
      by_cases short : n ≤ k
      · have e := strict _ (open_loop timing (fun _ => some false)) (fun _ _ _ _ _ _ => rfl)
        rw [no_overflow _ _ _ _ _ _ short, no_overflow _ _ _ _ _ _ short] at e
        omega
      omega
    by_cases held : Locked allow n
    · exact .inl ⟨live, held⟩
    right
    apply (graph_drops_iff pos timing s f k n hf hs h).mp
    intro q impl
    have e := strict _ (repeat_possible pos impl (n := n) (by omega)) (repeat_honors allow held)
    rwa [repeat_drops] at e
  · rintro (hold | old) q impl obey
    · exact (calendar_drops_iff s f k n hf hs h allow).mpr hold q obey
    · exact (graph_drops_iff pos timing s f k n hf hs h).mpr old q impl

/-- For always-active controllers the last decision still costs attempts. -/
theorem joint_pooled_iff (pos : Positive E) (timing : Timing E hub lag stamp)
    (s f k n : Nat) (hf : 0 < f) (hs : f < s) (h : History) (allow : Nat → Bool) :
    (∀ p : Strategy, Implements E hub lag stamp p → Follows allow (n+1) p →
        Active p → LowerCost s f n k h p) ↔
      Locked allow (n+1) ∨ Delayed E hub lag stamp (n+1) := by
  constructor
  · intro strict
    by_cases held : Locked allow (n+1)
    · exact .inl held
    right
    apply (graph_pooled_iff pos timing s f k n hf hs h).mp
    intro q impl work
    exact strict q impl (fun j lo hi no => False.elim (held ⟨j, lo, hi, no⟩)) work
  · rintro (hold | old) q impl obey work
    · exact (calendar_pooled_iff s f k n hf hs h allow).mpr hold q work obey
    · exact (graph_pooled_iff pos timing s f k n hf hs h).mpr old q impl work

/-- Once the universal drop criterion holds, the same graph and dates
also force a strictly higher pooled cost from each active controller. -/
theorem joint_win (pos : Positive E) (timing : Timing E hub lag stamp)
    (s f k n : Nat) (hf : 0 < f) (hs : f < s) (h : History) (allow : Nat → Bool)
    (gap : (k < n ∧ Locked allow n) ∨ (k+2 ≤ n ∧ Delayed E hub lag stamp n))
    (impl : Implements E hub lag stamp p) (obey : Follows allow (n+1) p) (work : Active p) :
    queueMass s f n h ack (drops k) < queueMass s f n h p (drops k) ∧
      LowerCost s f n k h p := by
  refine ⟨(joint_drops_iff pos timing s f k n hf hs h allow).mpr gap p impl obey,
    (joint_pooled_iff pos timing s f k n hf hs h allow).mpr ?_ p impl obey work⟩
  rcases gap with ⟨_, j, lo, hi, no⟩ | ⟨_, j, lo, hi, no⟩
  · exact .inl ⟨j, lo, by omega, no⟩
  · exact .inr ⟨j, lo, by omega, no⟩

end Routing.Telemetry

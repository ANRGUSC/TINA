import Std

/-!
# Withholding service on one finite queue

Both runs see the same arrival batches and potential service. Each slot first
accepts arrivals up to capacity K and drops the excess. It then attempts as
many queued units as its budget permits. On an up slot every attempt succeeds,
on a down slot every attempt fails and the units remain in the queue. All
counts are natural numbers. The comparison allows partial withholding as well
as whole-slot skips. A realized schedule can come from a history-dependent rule.

Only queue lengths and counts are modeled. There is no rerouting, expiry,
admission control, or feedback of attempts into the common service trace.
-/

namespace Waiting

structure Slot where
  batch : Nat
  budget : Nat
  up : Bool
  withheld : Nat
  deriving Repr, DecidableEq

inductive Policy where
  | peer
  | wait
  deriving Repr, DecidableEq

structure State where
  queue : Nat
  drops : Nat
  delivered : Nat
  attempts : Nat
  deriving Repr, DecidableEq

/-- The peer uses the full budget. Withholding beyond it just means a full skip. -/
def limit (s : Slot) : Policy → Nat
  | .peer => s.budget
  | .wait => s.budget - s.withheld

def ready (K : Nat) (s : Slot) (q : Nat) : Nat := min K (q + s.batch)

def rejected (K : Nat) (s : Slot) (q : Nat) : Nat := q + s.batch - K

def tried (K : Nat) (s : Slot) (p : Policy) (q : Nat) : Nat :=
  min (ready K s q) (limit s p)

def sent (K : Nat) (s : Slot) (p : Policy) (q : Nat) : Nat :=
  if s.up then tried K s p q else 0

def step (K : Nat) (s : Slot) (p : Policy) (x : State) : State :=
  { queue := ready K s x.queue - sent K s p x.queue
    drops := x.drops + rejected K s x.queue
    delivered := x.delivered + sent K s p x.queue
    attempts := x.attempts + tried K s p x.queue }

/-- State before slot t, with common initial occupancy q₀. A physical initial
queue has q₀ ≤ K. The comparison lemmas even allow excess at time zero. -/
def run (K q₀ : Nat) (σ : Nat → Slot) (p : Policy) : Nat → State
  | 0 => ⟨q₀, 0, 0, 0⟩
  | t + 1 => step K (σ t) p (run K q₀ σ p t)

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => total f t + f t

theorem total_pos_iff (f : Nat → Nat) (T : Nat) :
    0 < total f T ↔ ∃ t < T, 0 < f t := by
  induction T with
  | zero => simp [total]
  | succ T ih =>
    have pos : ∀ a b : Nat, 0 < a + b ↔ 0 < a ∨ 0 < b := by omega
    rw [total, pos, ih]
    constructor
    · rintro (⟨t, ht, hp⟩ | hp)
      · exact ⟨t, by omega, hp⟩
      · exact ⟨T, by omega, hp⟩
    · rintro ⟨t, ht, hp⟩
      by_cases h : t = T
      · subst t
        exact Or.inr hp
      · exact Or.inl ⟨t, by omega, hp⟩

variable (K q₀ : Nat) (σ : Nat → Slot)

theorem bounded (p : Policy) (T : Nat) (h : q₀ ≤ K) :
    (run K q₀ σ p T).queue ≤ K := by
  cases T with
  | zero => exact h
  | succ t =>
    simp only [run, step, ready]
    omega

theorem conservation (p : Policy) (T : Nat) :
    (run K q₀ σ p T).queue + (run K q₀ σ p T).drops +
      (run K q₀ σ p T).delivered = q₀ + total (fun t => (σ t).batch) T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    simp only [run, step, sent, tried, ready, rejected, total]
    split <;> omega

/-- Local monotonicity in occupancy and available service. -/
theorem step_queue_le (s : Slot) (a b : State) (h : a.queue ≤ b.queue) :
    (step K s .peer a).queue ≤ (step K s .wait b).queue := by
  simp only [step, sent, tried, ready, limit]
  split <;> omega

theorem queue_le (T : Nat) :
    (run K q₀ σ .peer T).queue ≤ (run K q₀ σ .wait T).queue := by
  induction T with
  | zero => exact Nat.le_refl _
  | succ t ih => exact step_queue_le K (σ t) _ _ ih

/-- Extra drops in a slot equal the part of the backlog gap hit by overflow. -/
def overflowGap (t : Nat) : Nat :=
  let a := (run K q₀ σ .peer t).queue
  let b := (run K q₀ σ .wait t).queue
  min (b - a) (b + (σ t).batch - K)

theorem drops_exact (T : Nat) :
    (run K q₀ σ .wait T).drops =
      (run K q₀ σ .peer T).drops + total (overflowGap K q₀ σ) T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    have h := queue_le K q₀ σ t
    rw [total]
    simp only [run, step, rejected, ih]
    unfold overflowGap
    dsimp only
    omega

theorem drops_le (T : Nat) :
    (run K q₀ σ .peer T).drops ≤ (run K q₀ σ .wait T).drops := by
  rw [drops_exact]
  omega

/-- Strict harm requires and suffices that at some arrival epoch the waiting
queue is strictly longer and its offered occupancy exceeds K. The peer can
also overflow at that epoch. -/
theorem drops_lt_iff (T : Nat) :
    (run K q₀ σ .peer T).drops < (run K q₀ σ .wait T).drops ↔
    ∃ t < T, (run K q₀ σ .peer t).queue < (run K q₀ σ .wait t).queue ∧
      K < (run K q₀ σ .wait t).queue + (σ t).batch := by
  rw [drops_exact, Nat.lt_add_right_iff_pos, total_pos_iff]
  apply exists_congr
  intro t
  unfold overflowGap
  dsimp only
  omega

/-- Extra peer deliveries split exactly into avoided losses and the remaining
queue-length difference. This is cumulative, not a claim about each slot. -/
theorem delivered_exact (T : Nat) :
    (run K q₀ σ .peer T).delivered =
      (run K q₀ σ .wait T).delivered + total (overflowGap K q₀ σ) T +
      ((run K q₀ σ .wait T).queue - (run K q₀ σ .peer T).queue) := by
  have hp := conservation K q₀ σ .peer T
  have hw := conservation K q₀ σ .wait T
  have hd := drops_exact K q₀ σ T
  have hq := queue_le K q₀ σ T
  omega

theorem delivered_le (T : Nat) :
    (run K q₀ σ .wait T).delivered ≤ (run K q₀ σ .peer T).delivered := by
  rw [delivered_exact]
  omega

/-- The cut in attempts at the peer's occupancy. In general the two actual
occupancies can differ, so this is a comparison at a common queue length. -/
def attemptCut (t : Nat) : Nat :=
  let q := (run K q₀ σ .peer t).queue
  tried K (σ t) .peer q - tried K (σ t) .wait q

theorem attemptCut_pos_iff (t : Nat) :
    0 < attemptCut K q₀ σ t ↔
      limit (σ t) .wait < tried K (σ t) .peer (run K q₀ σ .peer t).queue := by
  simp only [attemptCut, tried]
  omega

/-- Partial information bound, charging only suppressed attempts that would
have succeeded at the peer's queue length. -/
def missed (t : Nat) : Nat :=
  if (σ t).up then attemptCut K q₀ σ t else 0

theorem delivered_gap_le (T : Nat) :
    (run K q₀ σ .peer T).delivered ≤
      (run K q₀ σ .wait T).delivered + total (missed K q₀ σ) T := by
  induction T with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have hq := queue_le K q₀ σ t
    have hs : sent K (σ t) .peer (run K q₀ σ .peer t).queue ≤
        sent K (σ t) .wait (run K q₀ σ .wait t).queue + missed K q₀ σ t := by
      simp only [sent, missed, attemptCut, tried, ready]
      split <;> omega
    simp only [run, step, total]
    omega

theorem drops_gap_le (T : Nat) :
    (run K q₀ σ .wait T).drops ≤
      (run K q₀ σ .peer T).drops + total (missed K q₀ σ) T := by
  have hd := drops_exact K q₀ σ T
  have he := delivered_exact K q₀ σ T
  have hb := delivered_gap_le K q₀ σ T
  omega

/-- A realized guarantee on the trace. Every slot with a positive cut in
the budget must be down. No prediction procedure is assumed. -/
def OnlyBad (trace : Nat → Slot) (T : Nat) : Prop :=
  ∀ t < T, (trace t).up = true → (trace t).withheld = 0

theorem OnlyBad.mono {trace : Nat → Slot} {t T : Nat}
    (h : OnlyBad trace T) (ht : t ≤ T) : OnlyBad trace t :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi ht)

/-- Apply at any earlier prefix via `OnlyBad.mono` for equality of paths. -/
theorem onlyBad_paths (T : Nat) (h : OnlyBad σ T) :
    (run K q₀ σ .peer T).queue = (run K q₀ σ .wait T).queue ∧
    (run K q₀ σ .peer T).drops = (run K q₀ σ .wait T).drops ∧
    (run K q₀ σ .peer T).delivered = (run K q₀ σ .wait T).delivered ∧
    (run K q₀ σ .peer T).attempts =
      (run K q₀ σ .wait T).attempts + total (attemptCut K q₀ σ) T := by
  induction T with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨hq, hd, hy, ha⟩ := ih (h.mono (Nat.le_succ t))
    have hs : sent K (σ t) .peer (run K q₀ σ .peer t).queue =
        sent K (σ t) .wait (run K q₀ σ .peer t).queue := by
      by_cases hu : (σ t).up = true
      · simp [sent, hu, tried, limit, h t (Nat.lt_succ_self t) hu]
      · simp [sent, hu]
    have hm : tried K (σ t) .wait (run K q₀ σ .peer t).queue ≤
        tried K (σ t) .peer (run K q₀ σ .peer t).queue := by
      simp only [tried, limit]
      omega
    rw [total]
    simp only [run, step, ← hq, hd, hy, ha, hs, true_and]
    unfold attemptCut
    dsimp only
    omega

/-- Empty both systems by appending one common up slot with no new arrivals,
no withholding, and K service opportunities. -/
def drained (p : Policy) (T : Nat) : State :=
  step K ⟨0, K, true, 0⟩ p (run K q₀ σ p T)

theorem drained_eq (p : Policy) (T : Nat) (h₀ : q₀ ≤ K) :
    drained K q₀ σ p T =
      ⟨0, (run K q₀ σ p T).drops,
        (run K q₀ σ p T).delivered + (run K q₀ σ p T).queue,
        (run K q₀ σ p T).attempts + (run K q₀ σ p T).queue⟩ := by
  have hq := bounded K q₀ σ p T h₀
  cases p <;>
    simp [drained, step, sent, tried, limit, ready, rejected,
      Nat.min_eq_left hq, Nat.min_eq_right hq, Nat.sub_eq_zero_of_le hq]

theorem drained_delivered_exact (T : Nat) (h₀ : q₀ ≤ K) :
    (drained K q₀ σ .peer T).delivered =
      (drained K q₀ σ .wait T).delivered + total (overflowGap K q₀ σ) T := by
  rw [drained_eq K q₀ σ .peer T h₀, drained_eq K q₀ σ .wait T h₀]
  have hd := delivered_exact K q₀ σ T
  have hq := queue_le K q₀ σ T
  dsimp only
  omega

theorem onlyBad_drain (T : Nat) (h₀ : q₀ ≤ K) (h : OnlyBad σ T) :
    (drained K q₀ σ .peer T).delivered = (drained K q₀ σ .wait T).delivered ∧
    (drained K q₀ σ .peer T).attempts =
      (drained K q₀ σ .wait T).attempts + total (attemptCut K q₀ σ) T := by
  obtain ⟨hq, _, hy, ha⟩ := onlyBad_paths K q₀ σ T h
  rw [drained_eq K q₀ σ .peer T h₀, drained_eq K q₀ σ .wait T h₀]
  dsimp only
  omega

/-- Compare attempts per delivery by cross multiplication. The common positive
denominator is the drained delivery count. The numerator saving is exactly
`total (attemptCut K q₀ σ) T` by `onlyBad_drain`. A strict gain occurs exactly
when a skipped opportunity would actually have been used. -/
theorem onlyBad_rate_lt_iff (T : Nat) (h₀ : q₀ ≤ K) (h : OnlyBad σ T)
    (hpos : 0 < (drained K q₀ σ .peer T).delivered) :
    (drained K q₀ σ .wait T).attempts * (drained K q₀ σ .peer T).delivered <
      (drained K q₀ σ .peer T).attempts * (drained K q₀ σ .wait T).delivered ↔
    ∃ t < T, limit (σ t) .wait <
      tried K (σ t) .peer (run K q₀ σ .peer t).queue := by
  obtain ⟨hy, ha⟩ := onlyBad_drain K q₀ σ T h₀ h
  rw [← hy, Nat.mul_lt_mul_right hpos, ha, Nat.lt_add_right_iff_pos, total_pos_iff]
  simp only [attemptCut_pos_iff]

end Waiting

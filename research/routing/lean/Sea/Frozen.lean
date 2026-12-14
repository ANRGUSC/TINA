import Sea.Three

/-!
# Optimal loss at persistence one

The three exits are constant from monitoring through traffic. The held
controller therefore knows the mask. A slotwise controller sees the full
history of pre-offer queues and installed routes. Both use the same paid
switches. Expectations below are multiplied by the common mass 32.
-/

namespace Routing.Frozen

open Epoch Three Decision

/-! ## Mask-informed holds -/

abbrev Plan := M → List A

def heldLoss (L : Nat) (π : Plan) : Nat :=
  law.total fun X => (frozen L (start 0) X (π X)).loss

theorem held_value (L E : Nat) (hE : 0 < E) :
    law.total (frozenValue L E 0) = 15 + (L * E - min 3 E) := by
  have total (d : Nat) :
      law.total (fun X => if X 0 then 0 else if 0 < pop X then 1 else d) = 15 + d := by
    change 1*d + (5*0 + (5*1 + (5*0 + (5*1 + (5*0 + (5*1 + (1*0 + 0))))))) = _
    omega
  unfold frozenValue
  simpa [Nat.ne_of_gt hE] using total (L * E - min 3 E)

theorem held_optimum {L E : Nat} (hL : 2 ≤ L) (hE : 0 < E) :
    let v := 15 + (L * E - min 3 E)
    (∀ π : Plan, (∀ X, (π X).length = E) → v ≤ heldLoss L π) ∧
    ∃ π : Plan, (∀ X, (π X).length = E) ∧ heldLoss L π = v := by
  dsimp only
  rw [← held_value L E hE]
  constructor
  · intro π len
    apply law.total_le
    intro X _
    simpa only [len X] using frozen_lower hL 0 X (π X)
  · obtain ⟨π,h⟩ := Classical.skolem.mp (fun X : M => frozen_attained hL E 0 X)
    exact ⟨π, fun X => (h X).1, law.total_congr (fun X _ => (h X).2)⟩

/-! ## Slotwise policies

The history lists the most recent pre-offer observation first. From each
pair of successive installed routes one can read the earlier action.
The time and any fixed private seed may be used in the rule.
-/

abbrev History := List (A × M)
abbrev Policy := A → M → History → A

def drive (π : Policy) (X : M) (s : State 3) (h : History) : Nat → State 3
  | 0 => s
  | t+1 =>
    let i := π s.old s.q h
    drive π X (slot s ⟨i,X⟩) ((s.old,s.q) :: h) t

def drops (π : Policy) (T : Nat) (X : M) : Nat :=
  (drive π X (start 0) [] T).loss

def queueLoss (T : Nat) (π : Policy) : Nat := law.total (drops π T)

private theorem monotone (π : Policy) (X : M) (s : State 3) (h : History) (T : Nat) :
    s.loss ≤ (drive π X s h T).loss := by
  induction T generalizing s h with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [drive]
    refine Nat.le_trans ?_ (ih _ _)
    rw [slot_loss]
    exact Nat.le_add_right _ _

private theorem forced (π : Policy) (X : M) (s : State 3) (h : History) (t : Nat)
    (full : s.q s.old = true) :
    s.loss + 1 ≤ (drive π X s h (t+1)).loss := by
  rw [drive]
  refine Nat.le_trans ?_ (monotone π X _ _ _)
  rw [slot_loss]
  by_cases a : s.old = π s.old s.q h
  · simp [← a, full]
  · simp only [if_neg a, Nat.le_refl]

/-- A switch costs the present offer. Staying on a blocked exit leaves
a full installed relay, so the next offer is lost whatever the next action. -/
private theorem bad (π : Policy) (X : M) (s : State 3) (h : History) (t : Nat)
    (blocked : X s.old = false) :
    s.loss + 1 ≤ (drive π X s h (t+2)).loss := by
  rw [drive]
  by_cases a : s.old = π s.old s.q h
  · rw [← a]
    refine Nat.le_trans ?_ (forced π X _ _ _ ?_)
    · rw [slot_loss]
      omega
    · simp [slot, admitted, fill, blocked]
  · refine Nat.le_trans ?_ (monotone π X _ _ _)
    rw [slot_loss]
    simp [a]

private theorem all_dead (π : Policy) (s : State 3) (h : History) (T : Nat) :
    let z := drive π (fun _ => false) s h T
    z.loss + pop z.q = s.loss + pop s.q + T := by
  induction T generalizing s h with
  | zero => rfl
  | succ t ih =>
    let e : Event 3 := ⟨π s.old s.q h, fun _ => false⟩
    have y : (slot s e).delivered = s.delivered := by simp [slot, e]
    have bal := (slot_balance s e).1
    rw [y] at bal
    dsimp only
    rw [drive, ih]
    dsimp only [e] at bal
    omega

/-! ## A lower bound from the first two decisions -/

def first (π : Policy) := π 0 (fun _ => false) []

/-- On staying first, every mask with failed A gives this same second input. -/
def second (π : Policy) := π 0 (bits true false false) [(0,fun _ => false)]

private theorem change_first (π : Policy) (X : M) (t : Nat) (sw : first π ≠ 0) :
    1 ≤ drops π (t+1) X := by
  rw [drops, drive]
  refine Nat.le_trans ?_ (monotone π X _ _ _)
  rw [slot_loss]
  change 1 ≤ 0 + (if (0 : A) = first π then _ else 1)
  rw [if_neg (Ne.symm sw)]
  exact Nat.le_refl _

private theorem bad_pair (π : Policy) (X : M) (t : Nat)
    (stay : first π = 0) (failed : X 0 = false) (again : X (second π) = false) :
    2 ≤ drops π (t+4) X := by
  let s := slot (start 0) ⟨0,X⟩
  let h : History := [(0,fun _ => false)]
  have q : s.q = bits true false false := by
    funext j
    by_cases hj : j = 0 <;> simp [s, slot, admitted, fill, start, bits, hj, failed]
  have choice : π s.old s.q h = second π := by rw [q]; rfl
  rw [drops, drive]
  change 2 ≤ (drive π X (slot (start 0) ⟨first π,X⟩) h (t+3)).loss
  rw [stay]
  change 2 ≤ (drive π X s h (t+3)).loss
  rw [drive, choice]
  refine Nat.le_trans ?_ (bad π X _ _ _ again)
  rw [slot_loss]
  change 2 ≤ s.loss + (if (0 : A) = second π then (s.q (second π)).toNat else 1) + 1
  rw [q]
  split
  · rename_i eq
    rw [← eq, show (bits true false false 0).toNat = 1 from rfl]
    omega
  · omega

private theorem dead_pair (π : Policy) (t : Nat) :
    2 ≤ drops π (t+4) (fun _ => false) := by
  by_cases ha : first π = 0
  · exact bad_pair π _ t ha rfl rfl
  rw [drops, drive]
  refine Nat.le_trans ?_ (bad π _ _ _ (t+1) rfl)
  rw [slot_loss]
  change 2 ≤ 0 + (if (0 : A) = first π then _ else 1) + 1
  rw [if_neg (Ne.symm ha)]
  exact Nat.le_refl _

def dead (X : M) : Nat := if pop X = 0 then 1 else 0

/-- A lower bound on the first four drops, conditional on the initial
choice and the second choice following a first-slot failure. -/
def four (a i : A) (X : M) : Nat :=
  if pop X = 0 then 2
  else if a = 0 then
    if X 0 then 0 else if X i then 1 else 2
  else 1

private theorem four_value : ∀ a i : A, 22 ≤ law.total (four a i) := by decide

private theorem dead_value : law.total dead = 1 := by decide

private theorem four_lower (π : Policy) (X : M) (t : Nat) :
    four (first π) (second π) X + ((t+4)-5) * dead X ≤ drops π (t+4) X := by
  by_cases none : pop X = 0
  · have no : X = fun _ => false := by
      funext i
      apply Bool.eq_false_iff.mpr
      intro hi
      have hb := (pop_pos X).mpr ⟨i,hi⟩
      omega
    subst X
    have pair := dead_pair π t
    have z := all_dead π (start 0) [] (t+4)
    have cap := pop_le (drive π (fun _ => false) (start 0) [] (t+4)).q
    simp only [four, dead, pop_zero, if_true, Nat.mul_one, drops] at pair ⊢
    omega
  simp only [four, dead, if_neg none, Nat.mul_zero, Nat.add_zero]
  by_cases ha : first π = 0
  · rw [if_pos ha]
    cases hx : X 0 with
    | true => exact Nat.zero_le _
    | false =>
      cases hi : X (second π) with
      | true => exact bad π X (start 0) [] (t+2) hx
      | false => exact bad_pair π X t ha hx hi
  · rw [if_neg ha]
    exact change_first π X (t+3) ha

/-- The optimum is expressed for all traffic lengths, including partial
epochs. The linear tail starts once there is time to try all three relays. -/
def queueValue (T : Nat) : Nat :=
  if T < 2 then 0 else if T < 4 then 16 else 22 + (T-5)

theorem queue_lower (π : Policy) (T : Nat) : queueValue T ≤ queueLoss T π := by
  by_cases h : T < 2
  · simp [queueValue, h]
  by_cases k : T < 4
  · simp only [queueValue, if_neg h, if_pos k, queueLoss]
    have m : law.total (fun X => (!X 0).toNat) = 16 := by decide
    rw [← m]
    apply law.total_le
    intro X _
    cases hx : X 0 with
    | true => exact Nat.zero_le _
    | false =>
      rw [show T = T-2+2 by omega]
      exact bad π X (start 0) [] (T-2) hx
  · simp only [queueValue, if_neg h, if_neg k, queueLoss]
    rw [show T = T-4+4 by omega]
    have w := law.total_le (fun X _ => four_lower π X (T-4))
    rw [law.total_add, ← law.scale, dead_value, Nat.mul_one] at w
    exact Nat.le_trans (Nat.add_le_add_right (four_value _ _) _) w

/-! ## The least-occupied rule attains the lower bound -/

def greedy : Policy := fun b q _ => choose b q

/-- Either all buffers are full with no working exits, or the installed
relay is empty and working. Each new offer repeats this situation. -/
private def settled (X : M) (s : State 3) : Bool :=
  if pop X = 0 then s.q 0 && s.q 1 && s.q 2 else !s.q s.old && X s.old

private theorem settles (X : M) : settled X (drive greedy X (start 0) [] 5) = true := by
  have check : ∀ a b c : Bool, let Y := bits a b c
      settled Y (drive greedy Y (start 0) [] 5) = true := by decide
  have h := check (X 0) (X 1) (X 2)
  rw [eta] at h
  exact h

private theorem steady (X : M) (s : State 3) (h : History) (t : Nat)
    (hs : settled X s = true) :
    (drive greedy X s h t).loss = s.loss + t * dead X := by
  induction t generalizing s h with
  | zero => simp [drive]
  | succ t ih =>
    have step : settled X (tick s X) = true ∧ (tick s X).loss = s.loss + dead X := by
      by_cases none : pop X = 0
      · simp [settled, none] at hs
        have full (i : A) : s.q i = true := by
          have hi := (show ∀ j : A, j = 0 ∨ j = 1 ∨ j = 2 from by decide) i
          rcases hi with rfl | rfl | rfl
          · exact hs.1.1
          · exact hs.1.2
          · exact hs.2
        have no (i : A) : X i = false := by
          apply Bool.eq_false_iff.mpr
          intro hi
          have hb := (pop_pos X).mpr ⟨i,hi⟩
          omega
        constructor
        · simp [settled, none, tick, slot, admitted, choose, fill, full, no]
        · rw [tick, slot_loss]
          simp [dead, none, choose, full]
      · simp [settled, none] at hs
        constructor
        · simp [settled, none, tick, slot, admitted, choose, hs.1, hs.2]
        · rw [tick, slot_loss]
          simp [dead, none, choose, hs.1]
    rw [drive]
    change (drive greedy X (tick s X) ((s.old,s.q) :: h) t).loss = _
    rw [ih _ _ step.1, step.2, Nat.succ_mul]
    omega

theorem greedy_tail (X : M) (t : Nat) :
    drops greedy (t+5) X = drops greedy 5 X + t * dead X := by
  unfold drops
  rw [drive, drive, drive, drive, drive]
  exact steady X _ _ t (settles X)

theorem greedy_value (T : Nat) : queueLoss T greedy = queueValue T := by
  by_cases ht : T < 5
  · have h : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 ∨ T = 4 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  · have five : law.total (drops greedy 5) = 22 := by decide
    rw [show T = (T-5) + 5 by omega, queueLoss]
    rw [law.total_congr (fun X _ => greedy_tail X (T-5)), law.total_add,
      ← law.scale, five, dead_value]
    simp [queueValue, show ¬(T-5+5 < 2) by omega, show ¬(T-5+5 < 4) by omega]

theorem queue_optimum (T : Nat) :
    (∀ π : Policy, queueValue T ≤ queueLoss T π) ∧ queueLoss T greedy = queueValue T :=
  ⟨fun π => queue_lower π T, greedy_value T⟩

theorem frozen_gap {E : Nat} (hE : 2 ≤ E) :
    queueValue (3*E) = (15 + (3*E - min 3 E)) + (2 + min 3 E) := by
  simp only [queueValue, if_neg (show ¬(3*E < 2) by omega), if_neg (show ¬(3*E < 4) by omega)]
  omega

/-- At short horizons the ranking depends on the number of offers.
A queue-only sender can store two packets during one three-slot hold. -/
theorem frozen_ranking {L E : Nat} (hL : 2 ≤ L) (hE : 0 < E) :
    let r := 15 + (L * E - min 3 E)
    let q := queueValue (L*E)
    (r < q ↔ 4 ≤ L*E) ∧ (r = q ↔ L*E = 2) ∧ (q < r ↔ L*E = 3) := by
  have h := Nat.mul_le_mul_right E hL
  simp only [queueValue, if_neg (show ¬(L*E < 2) by omega)]
  split <;> omega

end Routing.Frozen

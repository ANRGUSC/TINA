import Sea.LanesRenewal

/-!
# A uniform large-hold estimate on parallel relays

Give the held controller the first mask and the full past at later decisions.
One unit of leading-order loss is choosing a blocked lane while a live one
exists. Both policies can suffer almost L losses when all exits are blocked.
The optimum per-offer gap differs from the minimum mean incidence of
these misses by at most n/L, where n is the number of lanes.
-/

namespace Routing.Lanes

open Decision Epoch Renewal

variable {n L : Nat}

private theorem miss_le (a : Fin n) (X : Mask n) :
    burden X + miss a X ≤ n := by
  have := Bool.toNat_le (!X a)
  have := pop_le X
  unfold burden miss
  split <;> omega

/-- One nonempty-mask miss costs L to first order. The sender's potential
absorbs the possible first-slot loss. -/
theorem stage_lower (hL : 2 ≤ L) (s t : State n) (a : Fin n) (X : Mask n) :
    (walk X s L).loss - s.loss + L * miss a X + account (advance hL s t a X) ≤
      charge L t.q t.old a X + (n + (s.q s.old).toNat) := by
  have h := onset hL s t a X
  have := miss_le a X
  rw [Nat.sub_mul, Nat.one_mul] at h
  omega

/-- A floor on drops for any sender, even with the mask sequence in advance. -/
def outage (L : Nat) (X : Mask n) : Nat := if pop X = 0 then L-n else 0

private theorem dead_replay (s : State n) (u : List (Fin n)) :
    let z := run s (u.map (fun i => ⟨i, fun _ => false⟩))
    z.loss + pop z.q = s.loss + pop s.q + u.length := by
  induction u generalizing s with
  | nil => rfl
  | cons i u ih =>
    let e : Event n := ⟨i, fun _ => false⟩
    have h := (slot_balance s e).1
    have hd : (slot s e).delivered = s.delivered := by simp [e, slot]
    rw [hd] at h
    change (run (slot s e) _).loss + pop (run (slot s e) _).q = _
    rw [ih (slot s e), List.length_cons]
    omega

theorem outage_stage (s : State n) (u : List (Fin n)) (X : Mask n) :
    s.loss + outage u.length X ≤ (run s (u.map (fun i => ⟨i,X⟩))).loss := by
  have hmono : s.loss ≤ (run s (u.map (fun i => ⟨i,X⟩))).loss := by
    induction u generalizing s with
    | nil => exact Nat.le_refl _
    | cons i u ih =>
      have h := ih (slot s ⟨i,X⟩)
      exact Nat.le_trans (by rw [slot_loss]; omega) h
  rcases Nat.eq_zero_or_pos (pop X) with hx | hx
  · rw [outage, if_pos hx, (pop_eq_zero_iff X).mp hx]
    rw [(pop_eq_zero_iff X).mp hx] at hmono
    have h := dead_replay s u
    have := pop_le (run s (u.map (fun i => ⟨i,fun _ => false⟩))).q
    dsimp only at h
    omega
  · rwa [outage, if_neg (Nat.ne_of_gt hx), Nat.add_zero]

/-- A realized choice on every slot. No measurability condition is needed. -/
def arbitraryRun (L : Nat) (s : State n) (u : Nat → Fin L → Fin n) : List (Mask n) → State n
  | [] => s
  | X :: xs => arbitraryRun L (run s ((List.ofFn (u 0)).map (fun i => ⟨i,X⟩)))
      (fun k => u (k+1)) xs

theorem outage_path (s : State n) (u : Nat → Fin L → Fin n) (xs : List (Mask n)) :
    s.loss + (xs.map (outage L)).sum ≤ (arbitraryRun L s u xs).loss := by
  induction xs generalizing s u with
  | nil => exact Nat.le_refl _
  | cons X xs ih =>
    have h := outage_stage s (List.ofFn (u 0)) X
    rw [List.length_ofFn] at h
    rw [arbitraryRun, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right h _) (ih _ _)

/-- A held choice can lose at most one on a live lane. When all exits
are blocked even a clairvoyant sender can store at most n offers. -/
theorem stage_upper (hL : 2 ≤ L) (t : State n) (a : Fin n) (X : Mask n) :
    charge L t.q t.old a X ≤ outage L X + L * miss a X + n := by
  unfold charge miss outage
  have hq := Bool.toNat_le (t.q a)
  rcases Nat.eq_zero_or_pos (pop X) with hx | hx
  · have ha : X a = false := by rw [(pop_eq_zero_iff X).mp hx]
    simp [ha, hx]
    omega
  · have := a.isLt
    cases hi : X a <;> cases hj : t.q a <;>
      simp [Nat.ne_of_gt hx, hi, hj] <;> (try split) <;> omega

abbrev LaneProcess (n : Nat) := Process (Joint n) (Fin n) (Mask n)

/-- Count only nonempty-mask misses. -/
def misses (R : LaneProcess n) (c r t : Nat) (α : Mask n → Fin n) (π : Strategy n) : Nat :=
  R.total c r t α π miss (fun _ => miss)

private theorem join_lower {g d u v z G D U k t n L : Nat}
    (now : g + L * u + z ≤ d + (n + v))
    (later : G + L * U ≤ D + k * (t*n + z)) :
    k*g + G + L * (k*u + U) ≤ k*d + D + k*((t+1)*n + v) := by
  have h := Nat.mul_le_mul_left k now
  rw [Nat.succ_mul]
  simp only [Nat.mul_add, Nat.mul_left_comm L k] at h later ⊢
  omega

private theorem join_upper {g d u G D U k t n L : Nat}
    (now : d ≤ g + L * u + n)
    (later : D ≤ G + L * U + k * (t*n)) :
    k*d + D ≤ k*g + G + L * (k*u + U) + k*((t+1)*n) := by
  have h := Nat.mul_le_mul_left k now
  rw [Nat.succ_mul]
  simp only [Nat.mul_add, Nat.mul_left_comm L k] at h later ⊢
  omega

private theorem tail_window (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L)
    (c r t : Nat) (π : Strategy n) (s : Joint n) (h : List (Fin n × Mask n)) :
    let R := process P b hL
    let Q := R.law.mass * (c+r)
    let G := R.tail c r π R.localCost t s h
    let F := R.tail c r π (fun _ _ => outage L) t s h
    let D := R.tail c r π R.remote t s h
    let U := R.tail c r π (fun _ => miss) t s h
    G + L * U ≤ D + Q^t * (t*n + account s) ∧
      D ≤ F + L * U + Q^t * (t*n) := by
  let R := process P b hL
  let Q := R.law.mass * (c+r)
  induction t generalizing s h with
  | zero => simp [Process.tail]
  | succ t ih =>
    let a := π s h
    have lower (X : Mask n) :
        R.localCost s a X + L * miss a X + account (R.step s a X) ≤
          R.remote s a X + (n + account s) :=
      Nat.le_trans (stage_lower hL s.sender s.controller a X)
        (Nat.add_le_add_left (Nat.add_le_add_left (flag_le_account s) _) _)
    have upper (X : Mask n) : R.remote s a X ≤ outage L X + L * miss a X + n :=
      stage_upper hL s.controller a X
    have lo := R.branch_le c r (R.old s) (fun X =>
      join_lower (lower X) (ih (R.step s a X) ((a,X)::h)).1)
    have hi := R.branch_le c r (R.old s) (fun X =>
      join_upper (upper X) (ih (R.step s a X) ((a,X)::h)).2)
    rw [Process.branch_add, Process.branch_scale, Process.branch_add R c r _
      _ (fun _ => Q^t * ((t+1)*n + account s)), Process.branch_const, ← Nat.mul_assoc,
      ← Nat.pow_succ'] at lo
    rw [Process.branch_add R c r _ _ (fun _ => Q^t * ((t+1)*n)), Process.branch_const,
      ← Nat.mul_assoc, ← Nat.pow_succ', Process.branch_add R c r _ _
        (fun X => L * (Q^t * miss a X + R.tail c r π (fun _ => miss) t (R.step s a X) ((a,X)::h))),
      Process.branch_scale] at hi
    exact ⟨lo, hi⟩

/-- The two reference totals use the same law over mask sequences. -/
def ruleLoss (R : LaneProcess n) (L : Nat) (b : Fin n) (c r t : Nat) : Nat :=
  R.traces c r t (fun X xs => (send L (start b) (X::xs)).loss)

def floorLoss (R : LaneProcess n) (L c r t : Nat) : Nat :=
  R.traces c r t (fun X xs => ((X::xs).map (outage L)).sum)

def allowance (R : LaneProcess n) (c r t : Nat) : Nat :=
  R.law.mass * ((R.law.mass * (c+r))^t * ((t+1)*n))

private theorem outage_total (R : LaneProcess n) (F : Faithful R)
    (L c r t : Nat) (α : Mask n → Fin n) (π : Strategy n) :
    R.total c r t α π (fun _ => outage L) (fun _ _ => outage L) = floorLoss R L c r t := by
  have aux (s : Joint n) (h : List (Fin n × Mask n)) (xs : List (Mask n)) :
      R.playCost π (fun _ _ => outage L) s h xs = (xs.map (outage L)).sum := by
    induction xs generalizing s h with
    | nil => rfl
    | cons X xs ih => rw [Process.playCost, ih, List.map_cons, List.sum_cons]
  rw [F.total_paths, floorLoss]
  apply congrArg (R.traces c r t)
  funext X xs
  rw [Process.cost, aux, List.map_cons, List.sum_cons]

/-- For every adaptive controller, compare physical losses with its
nonempty-mask misses. The lower side uses g. The upper side uses a
floor valid even for senders given all future masks. -/
theorem loss_window (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L)
    (c r t : Nat) (α : Mask n → Fin n) (π : Strategy n) :
    let R := process P b hL
    let U := misses R c r t α π
    let D := R.totalR c r t α π
    let err := allowance R c r t
    ruleLoss R L b c r t + L * U ≤ D + err ∧
      D ≤ floorLoss R L c r t + L * U + err := by
  let R := process P b hL
  let Q := R.law.mass * (c+r)
  have lower (X : Mask n) :
      R.firstG (α X) X + L * miss (α X) X + account (R.start (α X) X) ≤
        R.firstR (α X) X + (n + 0) := by
    have lo := stage_lower hL (start b) (start b) (α X) X
    exact lo
  have upper (X : Mask n) : R.firstR (α X) X ≤ outage L X + L * miss (α X) X + n :=
    stage_upper hL (start b) (α X) X
  have lo := R.law.total_le (fun X _ =>
    join_lower (lower X) (tail_window P b hL c r t π (R.start (α X) X) [(α X,X)]).1)
  have hi := R.law.total_le (fun X _ =>
    join_upper (upper X) (tail_window P b hL c r t π (R.start (α X) X) [(α X,X)]).2)
  rw [Law.total_add, ← Law.scale, Law.total_add R.law _
      (fun _ => Q^t * ((t+1)*n + 0)), Law.total_const, Nat.add_zero] at lo
  rw [Law.total_add R.law _ (fun _ => Q^t * ((t+1)*n)), Law.total_const,
    Law.total_add R.law _
      (fun X => L * (Q^t * miss (α X) X +
        R.tail c r π (fun _ => miss) t (R.start (α X) X) [(α X,X)])),
    ← Law.scale] at hi
  have a : R.totalG c r t α π + L * misses R c r t α π ≤
      R.totalR c r t α π + allowance R c r t := lo
  have d : R.totalR c r t α π ≤
      R.total c r t α π (fun _ => outage L) (fun _ _ => outage L) +
        L * misses R c r t α π + allowance R c r t := hi
  rw [outage_total R (faithful P b hL)] at d
  unfold R at a
  rw [total_sender] at a
  exact ⟨a,d⟩

/-! ## The exact optimal number of misses -/

/-- Unnormalized conditional risk of lane a given the last mask X. -/
def score (P : Law (Mask n)) (c r : Nat) (X : Mask n) (a : Fin n) : Nat :=
  c * P.mass * miss a X + r * P.total (miss a)

noncomputable def bestLane (P : Law (Mask n)) (b : Fin n) (c r : Nat) (X : Mask n) : Fin n :=
  letI : Nonempty (Fin n) := ⟨b⟩
  argmin (score P c r X)

noncomputable def risk (P : Law (Mask n)) (b : Fin n) (c r : Nat) (X : Mask n) : Nat :=
  score P c r X (bestLane P b c r X)

theorem risk_le (P : Law (Mask n)) (b : Fin n) (c r : Nat) (X : Mask n) (a : Fin n) :
    risk P b c r X ≤ score P c r X a := by
  letI : Nonempty (Fin n) := ⟨b⟩
  exact least_le (score P c r X) a

/-- Starting with a current observation, select any live lane if one exists. -/
def fresh (b : Fin n) (X : Mask n) := g (fun i => !X i) b

theorem miss_fresh (b : Fin n) (X : Mask n) : miss (fresh b X) X = 0 := by
  rcases Nat.eq_zero_or_pos (pop X) with hx | hx
  · simp [miss, hx]
  · obtain ⟨i,_,hi⟩ := List.countP_pos_iff.mp hx
    have h : (!X (fresh b X)) = false :=
      g_empty (fun j => !X j) b ⟨i, by simp [hi]⟩
    simp [miss, Nat.ne_of_gt hx, h]

/-- The subsequent policy depends only on the immediately preceding mask. -/
noncomputable def predict (P : Law (Mask n)) (b : Fin n) (c r : Nat) : Strategy n :=
  fun s _ => bestLane P b c r s.last

private def forecast (R : LaneProcess n) (c r : Nat) (f : Mask n → Nat) :
    Nat → Mask n → Nat
  | 0, _ => 0
  | t+1, X => (R.law.mass * (c+r))^t * f X + R.branch c r X (forecast R c r f t)

/-- The normalized mask law is unchanged by one copy/redraw step. -/
theorem stationary (R : LaneProcess n) (c r : Nat) (f : Mask n → Nat) :
    R.law.total (fun X => R.branch c r X f) =
      R.law.mass * (c+r) * R.law.total f := by
  unfold Process.branch
  rw [Law.total_add, ← Law.scale, Law.total_const]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

private theorem forecast_total (R : LaneProcess n) (c r t : Nat) (f : Mask n → Nat) :
    R.law.total (forecast R c r f t) =
      t * ((R.law.mass * (c+r))^(t-1) * R.law.total f) := by
  induction t with
  | zero =>
    change R.law.total (fun _ => 0) = _
    rw [Law.total_const]
    simp
  | succ t ih =>
    change R.law.total (fun X => (R.law.mass * (c+r))^t * f X +
        R.branch c r X (forecast R c r f t)) = _
    rw [Law.total_add, ← Law.scale, stationary, ih, Nat.succ_sub_one, Nat.succ_mul]
    cases t with
    | zero => simp
    | succ t =>
      rw [Nat.succ_sub_one, Nat.pow_succ']
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm]

private theorem miss_tail (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L)
    (c r t : Nat) (π : Strategy n) (s : Joint n) (h : List (Fin n × Mask n)) :
    let R := process P b hL
    let opt := forecast R c r (risk P b c r) t s.last
    opt ≤ R.tail c r π (fun _ => miss) t s h ∧
      R.tail c r (predict P b c r) (fun _ => miss) t s h = opt := by
  let R := process P b hL
  let win := predict P b c r
  let f := risk P b c r
  induction t generalizing h s with
  | zero => exact ⟨Nat.le_refl _, rfl⟩
  | succ t ih =>
    have hmin : f s.last ≤ R.branch c r (R.old s) (miss (π s h)) :=
      risk_le P b c r s.last (π s h)
    have hnext (X : Mask n) : forecast R c r f t X ≤
        R.tail c r π (fun _ => miss) t (R.step s (π s h) X) ((π s h,X)::h) :=
      (ih (R.step s (π s h) X) ((π s h,X)::h)).1
    have hw : (fun X => R.tail c r win (fun _ => miss) t (R.step s (win s h) X)
        ((win s h,X)::h)) = forecast R c r f t :=
      funext (fun X => (ih (R.step s (win s h) X) ((win s h,X)::h)).2)
    constructor
    · rw [Process.tail, Process.branch_add, Process.branch_scale, forecast]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hmin) (R.branch_le c r (R.old s) hnext)
    · rw [Process.tail, Process.branch_add, Process.branch_scale, forecast]
      exact congrArg (fun g => (R.law.mass * (c+r))^t * f s.last +
        R.branch c r s.last g) hw

/-- Integer mass of optimal misses over 1+t epochs. The first epoch can
avoid a miss. Divide by W [W(c+r)]^t for the expected count. -/
noncomputable def leading (P : Law (Mask n)) (b : Fin n) (c r t : Nat) : Nat :=
  t * ((P.mass * (c+r))^(t-1) * P.total (risk P b c r))

theorem miss_optimum (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L)
    (c r t : Nat) (α : Mask n → Fin n) (π : Strategy n) :
    let R := process P b hL
    leading P b c r t ≤ misses R c r t α π ∧
      misses R c r t (fresh b) (predict P b c r) = leading P b c r t := by
  let R := process P b hL
  let f := risk P b c r
  have h : R.law.total (forecast R c r f t) = leading P b c r t :=
    forecast_total R c r t f
  constructor
  · rw [← h]
    apply R.law.total_le
    intro X _
    exact Nat.le_trans
      (miss_tail P b hL c r t π (R.start (α X) X) [(α X,X)]).1 (Nat.le_add_left _ _)
  · rw [← h]
    apply R.law.total_congr
    intro X _
    simp only [miss_fresh, Nat.mul_zero, Nat.zero_add]
    exact (miss_tail P b hL c r t π (R.start (fresh b X) X) [(fresh b X,X)]).2

/-! ## Uniform estimate for optimized physical drops -/

abbrev Plan (n : Nat) := (Mask n → Fin n) × Strategy n

noncomputable def remoteOpt (R : LaneProcess n) (b : Fin n) (c r t : Nat) : Nat :=
  letI : Nonempty (Plan n) := ⟨fun _ => b, fun _ _ => b⟩
  least (fun p : Plan n => R.totalR c r t p.1 p.2)

/-- Bound the optimum, even if its attaining policy depends on L.
All quantities are unnormalized. The allowance is exactly the total
mask weight times n times the number of epochs. -/
theorem optimum_window (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L) (c r t : Nat) :
    let R := process P b hL
    let D := remoteOpt R b c r t
    let err := allowance R c r t
    ruleLoss R L b c r t + L * leading P b c r t ≤ D + err ∧
      D ≤ floorLoss R L c r t + L * leading P b c r t + err := by
  let R := process P b hL
  letI : Nonempty (Plan n) := ⟨fun _ => b, fun _ _ => b⟩
  let loss := fun p : Plan n => R.totalR c r t p.1 p.2
  let w := argmin loss
  have h := miss_optimum P b hL c r t w.1 w.2
  constructor
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left L h.1) _)
      (loss_window P b hL c r t w.1 w.2).1
  · have hi := (loss_window P b hL c r t (fresh b) (predict P b c r)).2
    rw [h.2] at hi
    exact Nat.le_trans (least_le loss (fresh b, predict P b c r)) hi

private theorem traces_le (R : LaneProcess n) (c r t : Nat)
    {f g : Mask n → List (Mask n) → Nat} (h : ∀ X xs, f X xs ≤ g X xs) :
    R.traces c r t f ≤ R.traces c r t g := by
  have tree (X : Mask n) (j k : List (Mask n) → Nat) (hjk : ∀ xs, j xs ≤ k xs) :
      R.tree c r t X j ≤ R.tree c r t X k := by
    induction t generalizing X j k with
    | zero => exact hjk []
    | succ t ih =>
      rw [Process.tree, Process.tree]
      exact R.branch_le c r X (fun Y => ih Y _ _ (fun xs => hjk (Y::xs)))
  exact R.law.total_le (fun X _ => tree X (f X) (g X) (h X))

/-- A candidate can choose its entire tape after seeing all masks. -/
abbrev Choices (n L : Nat) := Mask n → List (Mask n) → Nat → Fin L → Fin n

def choiceLoss (R : LaneProcess n) (b : Fin n) (c r t : Nat) (u : Choices n L) : Nat :=
  R.traces c r t (fun X xs => (arbitraryRun L (start b) (u X xs) (X::xs)).loss)

theorem choice_floor (R : LaneProcess n) (b : Fin n) (c r t : Nat) (u : Choices n L) :
    floorLoss R L c r t ≤ choiceLoss R b c r t u := by
  apply traces_le
  intro X xs
  exact Nat.le_trans (Nat.le_add_left _ _) (outage_path (start b) (u X xs) (X::xs))

private def slotChoice (X : Mask n) (s : State n) (L : Nat) (i : Fin L) : Fin n :=
  ((decisions X s L)[i.val]'(by rw [(walk_trace X s L).2]; exact i.isLt)).lane

private theorem decision_tape (X : Mask n) (s : State n) (L : Nat) :
    (List.ofFn (slotChoice X s L)).map (fun i => (⟨i,X⟩ : Event n)) = decisions X s L := by
  have he : List.ofFn (slotChoice X s L) = (decisions X s L).map Event.lane := by
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_map, (walk_trace X s L).2]
    · intro i h k
      rw [List.getElem_ofFn, List.getElem_map]
      rfl
  rw [he]
  clear he
  induction L generalizing s with
  | zero => rfl
  | succ L ih => rw [decisions, List.map_cons, List.map_cons, ih]

/-- The queue-only rule gives a tape in the space of arbitrary choices. -/
def ruleTape (L : Nat) (s : State n) : List (Mask n) → Nat → Fin L → Fin n
  | [], _, _ => s.old
  | X :: _, 0, i => slotChoice X s L i
  | X :: xs, j+1, i => ruleTape L (walk X s L) xs j i

theorem tape_replay (L : Nat) (s : State n) (xs : List (Mask n)) :
    arbitraryRun L s (ruleTape L s xs) xs = send L s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons X xs ih =>
    rw [arbitraryRun]
    change arbitraryRun L (run s ((List.ofFn (slotChoice X s L)).map (fun i => ⟨i,X⟩)))
      (ruleTape L (walk X s L) xs) xs = send L (walk X s L) xs
    rw [decision_tape, ← (walk_trace X s L).1, ih]

def queueChoices (L : Nat) (b : Fin n) : Choices n L :=
  fun X xs => ruleTape L (start b) (X::xs)

theorem queue_loss (R : LaneProcess n) (L : Nat) (b : Fin n) (c r t : Nat) :
    choiceLoss R b c r t (queueChoices L b) = ruleLoss R L b c r t := by
  simp only [choiceLoss, queueChoices, tape_replay, ruleLoss]

/-- Divide by W [W(c+r)]^t L(t+1). The error in the per-offer gap
is at most n/L, uniformly in the horizon and in persistence. -/
theorem limit_estimate (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L) (c r t Y : Nat)
    (hlo : floorLoss (process P b hL) L c r t ≤ Y)
    (hhi : Y ≤ ruleLoss (process P b hL) L b c r t) :
    let R := process P b hL
    let D := remoteOpt R b c r t
    let err := allowance R c r t
    Y + L * leading P b c r t ≤ D + err ∧ D ≤ Y + L * leading P b c r t + err := by
  obtain ⟨lo,hi⟩ := optimum_window P b hL c r t
  exact ⟨Nat.le_trans (Nat.add_le_add_right hhi _) lo,
    Nat.le_trans hi (Nat.add_le_add_right (Nat.add_le_add_right hlo _) _)⟩

theorem rule_estimate (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L) (c r t : Nat) :
    let R := process P b hL
    let Y := ruleLoss R L b c r t
    let D := remoteOpt R b c r t
    let err := allowance R c r t
    Y + L * leading P b c r t ≤ D + err ∧ D ≤ Y + L * leading P b c r t + err := by
  have h := choice_floor (process P b hL) b c r t (queueChoices L b)
  rw [queue_loss] at h
  exact limit_estimate P b hL c r t _ h (Nat.le_refl _)

/-- Any class of slotwise choices that can do at least as well as g.
In particular one may optimize over a class of causal queue policies. -/
theorem class_estimate {A : Type} [Nonempty A] (P : Law (Mask n)) (b : Fin n)
    (hL : 2 ≤ L) (c r t : Nat) (u : A → Choices n L)
    (hg : ∃ a, choiceLoss (process P b hL) b c r t (u a) ≤
      ruleLoss (process P b hL) L b c r t) :
    let R := process P b hL
    let Y := least (fun a => choiceLoss R b c r t (u a))
    let D := remoteOpt R b c r t
    let err := allowance R c r t
    Y + L * leading P b c r t ≤ D + err ∧ D ≤ Y + L * leading P b c r t + err := by
  let R := process P b hL
  let cost := fun a => choiceLoss R b c r t (u a)
  obtain ⟨a, ha⟩ := hg
  exact limit_estimate P b hL c r t (least cost)
    (choice_floor R b c r t (u (argmin cost))) (Nat.le_trans (least_le cost a) ha)

/-- Equal miss masses suffice. No independence of lane states is required. -/
theorem common_risk (P : Law (Mask n)) (b : Fin n) (c r M : Nat)
    (hm : ∀ a, P.total (miss a) = M) :
    P.total (risk P b c r) = P.mass * (r*M) := by
  rw [← Law.total_const]
  apply P.total_congr
  intro X _
  apply Nat.le_antisymm
  · have h := risk_le P b c r X (fresh b X)
    simpa only [score, miss_fresh, hm, Nat.mul_zero, Nat.zero_add] using h
  · unfold risk score
    rw [hm]
    exact Nat.le_add_left _ _

/-- The limiting coefficient is positive precisely for a positive redraw
rate and a possible nonempty-mask miss at every lane. -/
theorem risk_pos_iff (P : Law (Mask n)) (b : Fin n) (c r : Nat) :
    0 < P.total (risk P b c r) ↔ 0 < r ∧ ∀ a, 0 < P.total (miss a) := by
  constructor
  · intro h
    have hz := Nat.ne_of_gt h
    constructor
    · apply Nat.pos_of_ne_zero
      intro hr
      apply hz
      apply (P.total_zero_iff _).mpr
      intro X _
      have he := risk_le P b c r X (fresh b X)
      simpa [score, miss_fresh, hr] using he
    · intro a
      apply Nat.pos_of_ne_zero
      intro ha
      apply hz
      apply (P.total_zero_iff _).mpr
      intro X hx
      have he := risk_le P b c r X a
      simpa [score, (P.total_zero_iff _).mp ha X hx, ha] using he
  · rintro ⟨hr,hm⟩
    apply Nat.lt_of_lt_of_le (hm b)
    apply P.total_le
    intro X _
    have he : 0 < risk P b c r X :=
      Nat.lt_add_left _ (Nat.mul_pos hr (hm (bestLane P b c r X)))
    have h1 : miss b X ≤ 1 := by
      unfold miss
      split
      · omega
      · exact Bool.toNat_le _
    exact Nat.le_trans h1 he

/-- Restrict either policy class without relaxing its information rule.
The miss target must then be minimized over the same held policies.
The estimate holds even if the allowed plans depend on L. -/
theorem restricted_window {A : Type} [Nonempty A] (P : Law (Mask n)) (b : Fin n)
    (hL : 2 ≤ L) (c r t Y : Nat) (plans : A → Plan n)
    (hlo : floorLoss (process P b hL) L c r t ≤ Y)
    (hhi : Y ≤ ruleLoss (process P b hL) L b c r t) :
    let R := process P b hL
    let D := least (fun a => R.totalR c r t (plans a).1 (plans a).2)
    let U := least (fun a => misses R c r t (plans a).1 (plans a).2)
    let err := allowance R c r t
    Y + L * U ≤ D + err ∧ D ≤ Y + L * U + err := by
  let R := process P b hL
  let loss := fun a => R.totalR c r t (plans a).1 (plans a).2
  let count := fun a => misses R c r t (plans a).1 (plans a).2
  have w (a : A) := loss_window P b hL c r t (plans a).1 (plans a).2
  exact ⟨Nat.le_trans
    (Nat.add_le_add hhi (Nat.mul_le_mul_left L (least_le count (argmin loss))))
    (w (argmin loss)).1,
    Nat.le_trans (least_le loss (argmin count))
      (Nat.le_trans (w (argmin count)).2
        (Nat.add_le_add_right (Nat.add_le_add_right hlo _) _))⟩

/-- If actions are functions of the mask and action history, without
reading physical counters or queues, their miss count does not depend on
the number of slots per epoch. This allows restrictions on which mask
bits a history rule may use. -/
theorem misses_invariant {K : Nat} (P : Law (Mask n)) (b : Fin n)
    (hL : 2 ≤ L) (hK : 2 ≤ K) (c r t : Nat) (α : Mask n → Fin n)
    (π : List (Fin n × Mask n) → Fin n) :
    misses (process P b hL) c r t α (fun _ => π) =
      misses (process P b hK) c r t α (fun _ => π) := by
  let R := process P b hL
  let S := process P b hK
  let d := fun (_ : Joint n) => miss (n := n)
  have aux (i : Nat) (x y : Joint n) (h : List (Fin n × Mask n)) (e : x.last = y.last) :
      R.tail c r (fun _ => π) d i x h = S.tail c r (fun _ => π) d i y h := by
    induction i generalizing x y h with
    | zero => rfl
    | succ i ih =>
      have eq : R.branch c r (R.old x) = S.branch c r (S.old y) := by
        change R.branch c r x.last = S.branch c r y.last
        rw [e]
        rfl
      rw [Process.tail, Process.tail, eq]
      apply congrArg (S.branch c r (S.old y))
      funext X
      rw [ih (R.step x (π h) X) (S.step y (π h) X) ((π h,X)::h) rfl]
      rfl
  apply congrArg P.total
  funext X
  exact congrArg (fun z => (P.mass * (c+r))^t * miss (α X) X + z)
    (aux t (R.start (α X) X) (S.start (α X) X) [(α X,X)] rfl)

end Routing.Lanes

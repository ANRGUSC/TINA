import Sea.RateDual
import Sea.RatioFloor

/-!
# Delivery floors on the three-relay packet model

A traffic draw has mass 32. Policies choose installed routes before
admission. Only post-service queues and earlier routes feed back into
queue decisions. Recovery contributes once, after the final slot.
-/

namespace Routing.Rate

open Decision Epoch Three Frozen RatioFloor RateDual

abbrev Replay := M → State 3

def Y (f : Replay) := law.total fun X => accepted (f X)
def T (f : Replay) := law.total fun X => attempts (f X)
def queue (n : Nat) (π : Policy) : Replay := fun X => drive π X (start 0) [] n

/-! ## All causal policies over one traffic epoch -/

def s1 (a : A) (X : M) := slot (start 0) ⟨a,X⟩
def s2 (a b : A) (X : M) := slot (s1 a X) ⟨b,X⟩
def s3 (a b c : A) (X : M) := slot (s2 a b X) ⟨c,X⟩

def next (π : Policy) (a : A) (X : M) :=
  π a (s1 a X).q [(0, fun _ => false)]

def last (π : Policy) (a : A) (X : M) :=
  π (next π a X) (s2 a (next π a X) X).q [(a,(s1 a X).q), (0,fun _ => false)]

private theorem first_queue (a : A) (X Z : M)
    (h : a = 0 → X 0 = Z 0) : (s1 a X).q = (s1 a Z).q := by
  funext i
  by_cases e : (0 : A) = a
  · subst a
    by_cases k : i = 0
    · subst i
      simp [s1, slot, admitted, start, fill, h rfl]
    · simp [s1, slot, admitted, start, fill, k]
  · simp [s1, slot, admitted, start, e]

private theorem next_eq (π : Policy) (a : A) (X Z : M)
    (h : a = 0 → X 0 = Z 0) : next π a X = next π a Z := by
  rw [next, next, first_queue a X Z h]

private theorem last_eq (π : Policy) (a : A) (X Z : M)
    (h : a = 0 → X 0 = Z 0) (g : a = next π a X → X a = Z a) :
    last π a X = last π a Z := by
  have second_queue (b : A) (k : a = b → X a = Z a) :
      (s2 a b X).q = (s2 a b Z).q := by
    funext i
    by_cases e : (0 : A) = a
    · subst a
      by_cases w : i = 0
      · subst i
        by_cases j : (0 : A) = b
        · subst b
          simp [s2, s1, slot, admitted, start, fill, h rfl]
        · simp [s2, s1, slot, admitted, start, fill, j, h rfl]
      · by_cases j : (0 : A) = b
        · subst b
          simp [s2, s1, slot, admitted, start, fill, w]
        · simp [s2, s1, slot, admitted, start, fill, j, w]
    · by_cases j : a = b
      · subst b
        by_cases w : i = a
        · subst i
          simp [s2, s1, slot, admitted, start, fill, e, k rfl]
        · simp [s2, s1, slot, admitted, start, fill, e, w]
      · simp [s2, s1, slot, admitted, start, e, j]
  rw [last, last, ← next_eq π a X Z h, first_queue a X Z h, second_queue _ g]

/-- When the first action changes route, the second action gets no bit.
The last action then sees a bit only if the second action stayed. -/
def tree (a b₀ b₁ c₀ c₁ : A) : Replay := fun X =>
  let b := if a = 0 ∧ X 0 = false then b₀ else b₁
  let c := if (a = 0 ∨ a = b) ∧ X a = false then c₀ else c₁
  s3 a b c X

private theorem live_bit {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

theorem represent (π : Policy) :
    ∃ a b₀ b₁ c₀ c₁, queue 3 π = tree a b₀ b₁ c₀ c₁ := by
  let a := first π
  let D : M := fun _ => false
  let L : M := fun _ => true
  refine ⟨a, next π a D, next π a L, last π a D, last π a L, ?_⟩
  funext X
  change s3 a (next π a X) (last π a X) X = _
  have b : (if a = 0 ∧ X 0 = false then next π a D else next π a L) = next π a X := by
    split
    · rename_i h
      exact (next_eq π a X D (fun _ => h.2)).symm
    · rename_i h
      exact (next_eq π a X L (fun e => live_bit
        (fun w => h ⟨e,w⟩))).symm
  simp only [tree, b]
  split
  · rename_i h
    have e := last_eq π a X D (fun k => by rw [← k]; exact h.2) (fun _ => h.2)
    rw [e]
  · rename_i h
    have eq (k : a = 0 ∨ a = next π a X) : X a = true :=
      live_bit (fun w => h ⟨k,w⟩)
    have e := last_eq π a X L (fun k => by rw [← k]; exact eq (.inl k))
      (fun k => eq (.inr k))
    rw [e]

def price3 : Price := ⟨216,575,28,72,by decide,by decide⟩

abbrev Checks (f : Replay) :=
  Y f ≤ 80 ∧ 67 * Y f ≤ 24 * T f + 224 ∧
  (72 ≤ Y f → Y f = 80 ∧ 214 ≤ T f)

set_option maxHeartbeats 3000000 in
private theorem finite_trees : ∀ a b c d e : A, Checks (tree a b c d e) := by
  decide +kernel

theorem all_queues (π : Policy) : Checks (queue 3 π) := by
  obtain ⟨a,b,c,d,e,h⟩ := represent π
  rw [h]
  exact finite_trees a b c d e

def y3 (π : Policy) := Y (queue 3 π)
def t3 (π : Policy) := T (queue 3 π)

theorem deterministic (π : Policy) (ok : 72 ≤ y3 π) :
    y3 π = 80 ∧ 107 * y3 π ≤ 40 * t3 π := by
  have h := (all_queues π).2.2 ok
  unfold y3 t3
  omega

theorem support3 (π : Policy) : Support price3 1 (y3 π) (t3 π) := by
  have h := (all_queues π).2.1
  change (575 + 28) * Y (queue 3 π) ≤ 216 * T (queue 3 π) + 28 * (1 * 72)
  omega

theorem all_mixtures (P : Law Policy) (mass : 0 < P.mass)
    (ok : P.mass * 72 ≤ P.total y3) :
    0 < P.total y3 ∧ 575 * P.total y3 ≤ 216 * P.total t3 :=
  pooled price3 P y3 t3 (fun π _ => support3 π) mass ok

theorem queue_infeasible (P : Law Policy) (mass : 0 < P.mass) :
    5 * P.total y3 < P.mass * 432 := by
  rw [Law.scale]
  apply infeasible ⟨1,0,0,432,by decide,by decide⟩ P _ mass
  intro π _
  have h := (all_queues π).1
  change 5 * Y (queue 3 π) < 432
  omega

def endpoint (b : Bool) := if b then greedy else lastOnly 3

theorem queue_values :
    y3 (lastOnly 3) = 32 ∧ t3 (lastOnly 3) = 80 ∧
    y3 greedy = 80 ∧ t3 greedy = 214 := by decide +kernel

theorem queue_attained :
    let C := coin price3 32 80
    C.weight false = 8 ∧ C.weight true = 40 ∧
    Attains price3 C.mass (C.total (y3 ∘ endpoint)) (C.total (t3 ∘ endpoint)) ∧
    575 * 40 < 107 * 216 := by
  have a : y3 ∘ endpoint = pick 32 80 := by
    funext b
    cases b
    · exact queue_values.1
    · exact queue_values.2.2.1
  have b : t3 ∘ endpoint = pick 80 214 := by
    funext z
    cases z
    · exact queue_values.2.1
    · exact queue_values.2.2.2
  dsimp only
  rw [a, b]
  exact ⟨rfl, rfl, two_point price3 (by decide : 32 < 80) (by decide) (by decide)
    (by decide) (by decide), by decide⟩

/-! ## One held command independent of the traffic mask -/

def hold (a : A) : Replay := fun X => block 3 (start 0) ⟨a,X⟩
def hy (a : A) := Y (hold a)
def ht (a : A) := T (hold a)

theorem one_command : ∀ a : A,
    hy a = (if a = 0 then 64 else 48) ∧ ht a = (if a = 0 then 208 else 144) := by
  decide +kernel

theorem held_three (P : Law A) (mass : 0 < P.mass) :
    P.total hy < P.mass * 72 ∧ 3 * P.total hy ≤ P.total ht ∧
    48 * P.mass ≤ P.total hy := by
  have limits (a : A) : 48 ≤ hy a ∧ hy a < 72 ∧ 3 * hy a ≤ ht a := by
    rw [(one_command a).1, (one_command a).2]
    split <;> decide
  refine ⟨infeasible price3 P hy mass (fun a _ => (limits a).2.1), ?_, ?_⟩
  · rw [Law.scale]
    exact P.total_le (fun a _ => (limits a).2.2)
  · rw [Nat.mul_comm, ← Law.total_const]
    exact P.total_le (fun a _ => (limits a).1)

/-! ## Two held commands with a known frozen mask -/

abbrev Plan2 := M → A × A

def commands (a b : A) (X : M) := block 3 (hold a X) ⟨b,X⟩

def held (f : Plan2) : Replay := fun X => commands (f X).1 (f X).2 X

def best : Plan2 := fun X =>
  if X 0 then (0,0) else if X 1 then (1,1) else if X 2 then (2,2) else (1,0)

def none : M := bits false false false

theorem on_dead :
    let aa := commands 0 0 none
    let ba := commands 1 0 none
    (aa.setup, aa.rejected, aa.failed, accepted aa, attempts aa) = (0,5,6,1,13) ∧
    (ba.setup, ba.rejected, ba.failed, accepted ba, attempts ba) = (2,2,7,2,13) := by
  decide +kernel

theorem held_values :
    Y (held best) = 173 ∧ T (held best) = 355 ∧ 5 * Y (held best) > 864 := by
  decide +kernel

private theorem best_per_mask (X : M) (a b : A) :
    accepted (commands a b X) ≤ accepted (held best X) ∧
    355 * accepted (commands a b X) + 173 * attempts (held best X) ≤
      173 * attempts (commands a b X) + 355 * accepted (held best X) := by
  have check : ∀ i j k : Bool, ∀ u v : A, let x := bits i j k
      accepted (commands u v x) ≤ accepted (held best x) ∧
      355 * accepted (commands u v x) + 173 * attempts (held best x) ≤
        173 * attempts (commands u v x) + 355 * accepted (held best x) := by
    decide +kernel
  have h := check (X 0) (X 1) (X 2) a b
  rw [eta] at h
  exact h

theorem held_optimum (f : Plan2) :
    Y (held f) ≤ 173 ∧ 355 * Y (held f) ≤ 173 * T (held f) := by
  have h (x : M) := best_per_mask x (f x).1 (f x).2
  have a := law.total_le (fun x _ => (h x).1)
  have b := law.total_le (fun x _ => (h x).2)
  rw [Law.total_add, Law.total_add, ← Law.scale, ← Law.scale,
    ← Law.scale, ← Law.scale] at b
  change Y (held f) ≤ Y (held best) at a
  change 355 * Y (held f) + 173 * T (held best) ≤
    173 * T (held f) + 355 * Y (held best) at b
  rw [held_values.1] at a b
  rw [held_values.2.1] at b
  omega


/-! ## Explicit policies for six offers -/

/-- Only slot five changes across the three policies. If C is installed,
switch to a newly cleared relay when at least k of A and B have cleared.
Avoid a rejection on a completely full queue vector. -/
def probe (k : Nat) : Policy := fun b q h =>
  if q 0 && q 1 && q 2 then another b
  else if h.length = 4 ∧ b = 2 ∧ k ≤ (!q 0).toNat + (!q 1).toNat then
    if q 0 then 1 else 0
  else choose b q

def counts (k : Nat) (f : State 3 → Nat) :=
  total (probe k) f [3,3] (start 0) []

theorem frozen_probe : ∀ k : A,
    Y (queue 6 (probe (k.val + 1))) = 169 ∧
    T (queue 6 (probe (k.val + 1))) = 460 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem redraw_probe :
    (counts 1 accepted, counts 1 attempts) = (4862,13874) ∧
    (counts 2 accepted, counts 2 attempts) = (4922,14114) ∧
    (counts 3 accepted, counts 3 attempts) = (4928,14186) := by
  decide +kernel

/-- The independent draw gets weight one and the copy gets weight b.
The denominator is 1024 * (b + 1). -/
def points (b k : Nat) :=
  (b * 32 * Y (queue 6 (probe k)) + counts k accepted,
   b * 32 * T (queue 6 (probe k)) + counts k attempts)

theorem two_epoch_points :
    points 15 1 = (2*42991,2*117337) ∧
    points 15 2 = (2*43021,2*117457) ∧
    points 15 3 = (2*43024,2*117493) ∧
    points 1 1 = (2*5135,2*14297) ∧
    points 1 2 = (2*5165,2*14417) ∧
    points 1 3 = (2*5168,2*14453) := by
  obtain ⟨u,v,w⟩ := redraw_probe
  have a : Y (queue 6 (probe 1)) = 169 ∧ T (queue 6 (probe 1)) = 460 := frozen_probe 0
  have b : Y (queue 6 (probe 2)) = 169 ∧ T (queue 6 (probe 2)) = 460 := frozen_probe 1
  have c : Y (queue 6 (probe 3)) = 169 ∧ T (queue 6 (probe 3)) = 460 := frozen_probe 2
  simp only [Prod.mk.injEq] at u v w
  simp only [points, a, b, c, u, v, w]
  decide

/-! ## A lower bound before the first successful frozen exit -/

def score (s : State 3) := 137 * attempts s + 380 * s.loss

abbrev Compatible (q X : M) := ∀ i : A, q i = true → X i = false

private theorem resident (s : State 3) (a : A) (X : M)
    (h : Compatible s.q X) :
    let z := slot s ⟨a,X⟩
    Compatible z.q X ∧ pop s.q ≤ pop z.q ∧
      score s + (274 + 137 * pop s.q) ≤ score z := by
  let z := slot s ⟨a,X⟩
  have form : z.q = if s.old = a ∧ X a = false then fill s.q a else s.q := by
    funext j
    have keep : (s.q j && !X j) = s.q j := by
      cases k : s.q j
      · rfl
      · simp [h j k]
    by_cases same : s.old = a
    · by_cases eq : j = a
      · subst j
        cases k : X a
        · simp [z, slot, admitted, same, fill, k]
        · have absent : s.q a = false := by
            cases y : s.q a
            · rfl
            · have := h a y
              simp [k] at this
          simp [z, slot, admitted, same, fill, k, absent]
      · cases k : X a <;> simp [z, slot, admitted, same, fill, k, eq, keep]
    · simp [z, slot, admitted, same, keep]
  have grow : pop s.q ≤ pop z.q := by
    rw [form]
    split
    · have := pop_fill s.q a
      cases b : s.q a <;> simp [b] at this <;> omega
    · exact Nat.le_refl _
  refine ⟨?_, grow, ?_⟩
  · intro i hi
    cases e : X i
    · rfl
    · simp [slot, e] at hi
  · have r : s.rejected ≤ z.rejected := Nat.le_add_right _ _
    have m : s.setup ≤ z.setup := Nat.le_add_right _ _
    have f : z.failed = s.failed + pop z.q := rfl
    have bal : Balance s z 1 := slot_balance s ⟨a,X⟩
    change score s + (274 + 137 * pop s.q) ≤ score z
    unfold Balance at bal
    unfold score attempts State.loss at *
    omega

private theorem tail_bound (π : Policy) (X : M) (s : State 3)
    (h : History) (n : Nat) (ok : Compatible s.q X) :
    score s + n * (274 + 137 * pop s.q) ≤ score (drive π X s h n) := by
  induction n generalizing s h with
  | zero => simp [drive]
  | succ n ih =>
    have step := resident s (π s.old s.q h) X ok
    have grow := Nat.mul_le_mul_left n (Nat.add_le_add_left
      (Nat.mul_le_mul_left 137 step.2.1) 274)
    rw [drive, Nat.succ_mul]
    have later := ih _ ((s.old,s.q)::h) step.1
    omega

private theorem no_success (s : State 3) (X : M) (a : A)
    (ok : Compatible (slot s ⟨a,none⟩).q X) :
    Compatible s.q X ∧ slot s ⟨a,X⟩ = slot s ⟨a,none⟩ := by
  have h (j : A) (hj : admitted s ⟨a,none⟩ j = true) : X j = false :=
    ok j (by simp only [slot, hj]; simp [none, bits])
  have old : Compatible s.q X := by
    intro j full
    apply h
    unfold admitted
    split <;> simp [fill, full]
  have keep : (fun j => admitted s ⟨a,X⟩ j && !X j) = admitted s ⟨a,none⟩ := by
    funext j
    change (admitted s ⟨a,none⟩ j && !X j) = _
    cases hj : admitted s ⟨a,none⟩ j <;> simp [h j, *]
  have clear : (fun j => admitted s ⟨a,X⟩ j && X j) = (fun _ => false) := by
    funext j
    change (admitted s ⟨a,none⟩ j && X j) = _
    cases hj : admitted s ⟨a,none⟩ j <;> simp [h j, *]
  refine ⟨old, ?_⟩
  simp only [slot, keep, clear]
  have eq : none = fun _ => false := by funext j; simp [none, bits]
  rw [eq]
  simp [admitted]

def onMasks (s : State 3) (f : Replay) (X : M) :=
  if Compatible s.q X then score (f X) else 0

/-- A successful first test permits the optimistic cost for a live suffix. -/
def hit (s : State 3) (a : A) (n : Nat) (X : M) :=
  if Compatible (slot s ⟨a,none⟩).q X then 0
  else if Compatible s.q X then
    let z := slot s ⟨a,X⟩
    score z + n * (274 + 137 * pop z.q)
  else 0

def minimum (f : A → Nat) := min (f 0) (min (f 1) (f 2))

/-- Only the history with no successful departure remains to be optimized. -/
def before : Nat → State 3 → Nat
  | 0, s => law.total (onMasks s (fun _ => s))
  | n+1, s => minimum fun a =>
      law.total (hit s a n) + before n (slot s ⟨a,none⟩)

private theorem minimum_le (f : A → Nat) (a : A) : minimum f ≤ f a := by
  unfold minimum
  have : a = 0 ∨ a = 1 ∨ a = 2 := (show ∀ i : A, i = 0 ∨ i = 1 ∨ i = 2 from by decide) a
  rcases this with rfl | rfl | rfl
  · exact Nat.min_le_left _ _
  · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)

theorem before_bound (π : Policy) (n : Nat) (s : State 3) (h : History) :
    before n s ≤ law.total (onMasks s (fun X => drive π X s h n)) := by
  induction n generalizing s h with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    let a := π s.old s.q h
    let z := slot s ⟨a,none⟩
    let hist := (s.old,s.q) :: h
    rw [before]
    refine Nat.le_trans (minimum_le _ a) ?_
    refine Nat.le_trans (Nat.add_le_add_left (ih z hist) _) ?_
    rw [← Law.total_add]
    apply law.total_le
    intro X _
    change hit s a n X + onMasks z (fun m => drive π m z hist n) X ≤
      onMasks s (fun m => drive π m (slot s ⟨a,m⟩) hist n) X
    unfold onMasks hit
    unfold z
    by_cases k : Compatible (slot s ⟨a,none⟩).q X
    · have no := no_success s X a k
      simp only [if_pos k, if_pos no.1, no.2, Nat.zero_add, Nat.le_refl]
    · by_cases ok : Compatible s.q X
      · simp only [if_neg k, if_pos ok, Nat.add_zero]
        exact tail_bound π X _ hist n (resident s a X ok).1
      · simp only [if_neg k, if_neg ok, Nat.zero_add, Nat.le_refl]

set_option maxHeartbeats 4000000 in
theorem before_value : before 6 (start 0) = 71760 := by decide +kernel

private theorem balance (π : Policy) (X : M) (s : State 3) (h : History) (n : Nat) :
    let z := drive π X s h n
    accepted z + z.loss = accepted s + s.loss + n := by
  induction n generalizing s h with
  | zero => rfl
  | succ n ih =>
    let a := π s.old s.q h
    have step := (slot_balance s ⟨a,X⟩).1
    change accepted (drive π X (slot s ⟨a,X⟩) ((s.old,s.q)::h) n) +
      (drive π X (slot s ⟨a,X⟩) ((s.old,s.q)::h) n).loss = _
    rw [ih]
    unfold accepted
    omega

def y6 (π : Policy) := Y (queue 6 π)
def t6 (π : Policy) := T (queue 6 π)

theorem queue_six (π : Policy) :
    y6 π ≤ 169 ∧ 380 * y6 π ≤ 137 * t6 π + 1200 := by
  have base := before_bound π 6 (start 0) []
  rw [before_value] at base
  have eq : onMasks (start 0) (queue 6 π) =
      fun X => 137 * attempts (queue 6 π X) + 380 * (queue 6 π X).loss := by
    funext X
    simp [onMasks, Compatible, start, score]
  change 71760 ≤ law.total (onMasks (start 0) (queue 6 π)) at base
  rw [eq, Law.total_add, ← Law.scale, ← Law.scale] at base
  change 71760 ≤ 137 * t6 π + 380 * queueLoss 6 π at base
  have count (X : M) : accepted (queue 6 π X) + drops π 6 X = 6 := by
    simpa only [queue, drops, start, accepted, pop_zero] using
      balance π X (start 0) [] 6
  have total_eq := law.total_congr (fun X _ => count X)
  rw [Law.total_add, Law.total_const, mass] at total_eq
  change y6 π + queueLoss 6 π = 32 * 6 at total_eq
  have minLoss : 23 ≤ queueLoss 6 π := queue_lower π 6
  omega

def price6 : Price := ⟨411,1115,25,144,by decide,by decide⟩

theorem frozen_lower (P : Law Policy) (mass : 0 < P.mass)
    (ok : P.mass * 144 ≤ P.total y6) :
    0 < P.total y6 ∧ 1115 * P.total y6 ≤ 411 * P.total t6 := by
  apply pooled price6 P y6 t6 _ mass ok
  intro π _
  have h := (queue_six π).2
  change (1115+25) * y6 π ≤ 411 * t6 π + 25 * (1 * 144)
  omega

def endpoints6 (b : Bool) := if b then probe 1 else lastOnly 6

theorem frozen_attained :
    let C := coin price6 32 169
    C.weight false = 25 ∧ C.weight true = 112 ∧
    Attains price6 C.mass (C.total (y6 ∘ endpoints6)) (C.total (t6 ∘ endpoints6)) := by
  have a : y6 ∘ endpoints6 = pick 32 169 := by
    funext b
    cases b
    · decide +kernel
    · exact (frozen_probe 0).1
  have b : t6 ∘ endpoints6 = pick 80 460 := by
    funext z
    cases z
    · decide +kernel
    · exact (frozen_probe 0).2
  dsimp only
  rw [a,b]
  exact ⟨rfl, rfl, two_point price6 (by decide : 32 < 169) (by decide) (by decide)
    (by decide) (by decide)⟩

/-! ## Positive-redraw coins at three quarters -/

/-- Spend three offers on A to B to C to A, then test in order. -/
def late : Policy := fun b q h =>
  if h.length < 3 then (if b = 0 then 1 else if b = 1 then 2 else 0)
  else choose b q

def initial (b : Nat) (π : Policy) :=
  (b * 32 * y6 π + total π accepted [3,3] (start 0) [],
   b * 32 * t6 π + total π attempts [3,3] (start 0) [])

theorem left_endpoints :
    initial 15 (lastOnly 6) = (16384,40960) ∧
    initial 1 late = (5120,13696) := by decide +kernel

def toss (u v : Nat) (x z : Nat × Nat) :=
  (u * x.1 + v * z.1, u * x.2 + v * z.2)

/-- These checks certify attainable pairs, without an optimality claim. -/
theorem redraw_coins :
    let a := toss 6127 28672 (initial 15 (lastOnly 6)) (points 15 1)
    let b := toss 527 2048 (initial 1 late) (points 1 1)
    2 * a.1 = 9 * 16384 * 34799 ∧ 34799 * a.2 = 94666 * a.1 ∧
    2 * b.1 = 9 * 2048 * 2575 ∧ 185400 * b.2 = 513893 * b.1 := by
  dsimp only
  rw [left_endpoints.1, left_endpoints.2, two_epoch_points.1, two_epoch_points.2.2.2.1]
  decide

end Routing.Rate

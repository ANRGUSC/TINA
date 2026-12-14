import Sea.Frozen

/-!
# A pooled attempts bound at every persistence

Use the queue-only history policy and the exact slot transitions.
Each fresh draw begins a segment of arbitrary deterministic length.
This includes segments where the new mask repeats the previous one.
-/

namespace Routing.RatioFloor

open Epoch Three Decision Frozen

abbrev S := State 3

/-- Delivered plus resident counts increase by exactly one per admission. -/
def accepted (s : S) := s.delivered + pop s.q

def attempts (s : S) := s.attempts + pop s.q

theorem half : ∀ i : A, law.total (fun X => (!X i).toNat) = 16 := by decide

private theorem admissions (π : Policy) (X : M) (s : S) (h : History) (t : Nat) :
    accepted (drive π X s h t) ≤ accepted s + t := by
  induction t generalizing s h with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    let e : Event 3 := ⟨π s.old s.q h, X⟩
    rw [drive]
    refine Nat.le_trans (ih (slot s e) _) ?_
    have bal := (slot_balance s e).1
    have step := slot_loss s e
    unfold accepted
    omega

private theorem fails (π : Policy) (X : M) (s : S) (h : History) (t : Nat) :
    s.failed ≤ (drive π X s h t).failed := by
  induction t generalizing s h with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [drive]
    exact Nat.le_trans (Nat.le_add_right _ _) (ih (slot s ⟨π s.old s.q h, X⟩) _)

private theorem blocked (π : Policy) (X : M) (s : S) (h : History) (i : A) (t : Nat)
    (bad : X i = false)
    (tested : admitted s ⟨π s.old s.q h, X⟩ i = true) :
    s.failed + (t+1) ≤ (drive π X s h (t+1)).failed := by
  induction t generalizing s h <;>
    have persist : (slot s ⟨π s.old s.q h, X⟩).q i = true := by simp [slot, tested, bad]
  all_goals
    have more : s.failed + 1 ≤ (slot s ⟨π s.old s.q h, X⟩).failed :=
      Nat.add_le_add_left ((pop_pos _).mpr ⟨i, persist⟩) _
  case zero => exact more
  case succ t ih =>
    rw [drive]
    let r := slot s ⟨π s.old s.q h, X⟩
    have test : admitted r ⟨π r.old r.q ((s.old,s.q)::h), X⟩ i = true := by
      have hi : r.q i = true := persist
      unfold admitted
      split <;> simp [fill, hi]
    have next := ih r ((s.old,s.q)::h) test
    change s.failed + (t+1+1) ≤ (drive π X r ((s.old,s.q)::h) (t+1)).failed
    change s.failed + 1 ≤ r.failed at more
    omega

/-- Once any lane is tested, the mask that blocks it makes one failure
per remaining slot. Before the first test the state is independent of X. -/
theorem segment (π : Policy) (s : S) (h : History) (t : Nat) :
    law.total (fun X => accepted (drive π X s h t)) + 64*s.failed ≤
      2*law.total (fun X => (drive π X s h t).failed) + 32*accepted s := by
  induction t generalizing s h with
  | zero =>
    simp only [drive, Law.total_const, mass]
    omega
  | succ t ih =>
    let j := π s.old s.q h
    by_cases test : ∃ i : A, admitted s ⟨j, fun _ => false⟩ i = true
    · obtain ⟨i, hi⟩ := test
      have bound (X : M) :
          s.failed + (t+1)*(!X i).toNat ≤ (drive π X s h (t+1)).failed := by
        cases hx : X i with
        | true => simpa using fails π X s h (t+1)
        | false =>
          simpa using blocked π X s h i t hx hi
      have a := law.total_le (fun X _ => admissions π X s h (t+1))
      have b := law.total_le (fun X _ => bound X)
      rw [Law.total_const, mass] at a
      rw [Law.total_add, Law.total_const, ← Law.scale, half, mass] at b
      omega
    · have change : s.old ≠ j := by
        intro eq
        exact test ⟨j, by simp [admitted, eq, fill]⟩
      have empty : s.q = fun _ => false := by
        funext i
        exact Bool.eq_false_iff.mpr (fun hi => test ⟨i, by simp [admitted, change, hi]⟩)
      let r : S := { s with old := j, setup := s.setup + 1 }
      have step (X : M) : slot s ⟨j,X⟩ = r := by
        simp [slot, r, admitted, change, empty, toll]
      have same (X : M) :
          drive π X s h (t+1) = drive π X r ((s.old,s.q)::h) t := by
        rw [drive, show π s.old s.q h = j from rfl, step]
      simp only [same]
      exact ih r _

def remember (π : Policy) (X : M) (s : S) (h : History) : Nat → History
  | 0 => h
  | t+1 => remember π X (slot s ⟨π s.old s.q h,X⟩) ((s.old,s.q)::h) t

/-- Weighted terminal counters after independent segments. At a boundary
neither the queues nor the controller's observed history are reset. -/
def total (π : Policy) (f : S → Nat) : List Nat → S → History → Nat
  | [], s, _ => f s
  | t::ts, s, h => law.total fun X =>
    total π f ts (drive π X s h t) (remember π X s h t)

theorem failure_bound (π : Policy) (ts : List Nat) (s : S) (h : History) :
    total π accepted ts s h + 32^ts.length * (2*s.failed) ≤
      2*total π State.failed ts s h + 32^ts.length * accepted s := by
  induction ts generalizing s h with
  | nil =>
    simp only [total, List.length_nil, Nat.pow_zero, Nat.one_mul]
    omega
  | cons t ts ih =>
    have later := law.total_le (fun X _ => ih (drive π X s h t) (remember π X s h t))
    rw [Law.total_add, Law.total_add, ← Law.scale, ← Law.scale,
      ← Law.scale, ← Law.scale] at later
    have first := Nat.mul_le_mul_left (32^ts.length) (segment π s h t)
    simp only [List.length_cons, total, Nat.pow_succ, Nat.mul_add, ← Nat.mul_assoc] at first ⊢
    simp only [← Nat.mul_assoc] at later
    rw [Nat.mul_assoc (32^ts.length) 32 2, show 32*2 = 64 from rfl]
    omega

def Ledger (s : S) := attempts s = 2 * accepted s + s.rejected + s.failed

private theorem ledger_step (s : S) (e : Event 3) (h : Ledger s) : Ledger (slot s e) := by
  have bal := slot_balance s e
  unfold Balance State.loss at bal
  unfold Ledger attempts accepted at *
  omega

private theorem ledger_drive (π : Policy) (X : M) (s : S) (h : History) (t : Nat)
    (ok : Ledger s) : Ledger (drive π X s h t) := by
  induction t generalizing s h with
  | zero => exact ok
  | succ t ih =>
    rw [drive]
    exact ih _ _ (ledger_step _ _ ok)

theorem ledger_total (π : Policy) (ts : List Nat) (s : S) (h : History)
    (ok : Ledger s) :
    total π attempts ts s h = 2*total π accepted ts s h +
      total π State.rejected ts s h + total π State.failed ts s h := by
  induction ts generalizing s h with
  | nil => exact ok
  | cons t ts ih =>
    simp only [total]
    have z := law.total_congr (fun X _ =>
      ih (drive π X s h t) (remember π X s h t) (ledger_drive π X s h t ok))
    rw [Law.total_add, Law.total_add, ← Law.scale] at z
    exact z

/-- After full recovery every admission is one delivery. For a positive
denominator this is a pooled cost of at least five halves. -/
theorem pooled_floor (π : Policy) (ts : List Nat) (b : A) :
    5 * total π accepted ts (start b) [] ≤ 2 * total π attempts ts (start b) [] := by
  have credit := failure_bound π ts (start b) []
  have ok : Ledger (start b) := by simp [Ledger, accepted, attempts, start]
  have tally := ledger_total π ts (start b) [] ok
  have no : accepted (start b) = 0 := by simp [accepted, start]
  rw [no, show (start b).failed = 0 from rfl, Nat.mul_zero] at credit
  omega

/-! ## An attaining policy at every positive horizon -/

def another (i : A) : A := if i = 0 then 1 else 0

def lastOnly (H : Nat) : Policy :=
  fun i _ h => if h.length + 1 = H then i else another i

private def Quiet (s : S) :=
  s.q = (fun _ => false) ∧ s.delivered = 0 ∧ s.attempts = 0

private def swap (s : S) : S := { s with old := another s.old, setup := s.setup+1 }

private theorem empty_swap (H : Nat) (s : S) (h : History) (q : Quiet s)
    (more : h.length+1 < H) (X : M) :
    slot s ⟨lastOnly H s.old s.q h, X⟩ = swap s := by
  have diff : s.old ≠ another s.old := (show ∀ i : A, i ≠ another i from by decide) _
  simp [lastOnly, Nat.ne_of_lt more, slot, admitted, diff, q.1, toll, swap]

private theorem remember_length (π : Policy) (X : M) (s : S) (h : History) (t : Nat) :
    (remember π X s h t).length = h.length + t := by
  induction t generalizing s h with
  | zero => rfl
  | succ t ih =>
    rw [remember, ih, List.length_cons]
    omega

private theorem untouched (H : Nat) (s : S) (h : History) (t : Nat)
    (q : Quiet s) (before : h.length+t < H) (X : M) :
    Quiet (drive (lastOnly H) X s h t) := by
  induction t generalizing s h with
  | zero => exact q
  | succ t ih =>
    rw [drive, empty_swap H s h q (by omega)]
    exact ih _ _ q (by simp only [List.length_cons]; omega)

private theorem final_slot (s : S) (X : M) (q : Quiet s) :
    let z := slot s ⟨s.old,X⟩
    accepted z = 1 ∧ attempts z = 2 + (!X s.old).toNat := by
  have item : ∀ i : A, ∀ a b c : Bool,
      let x := bits a b c
      let z := slot (start i) ⟨i,x⟩
      accepted z = 1 ∧ attempts z = 2 + (!x i).toNat := by decide
  have ok := item s.old (X 0) (X 1) (X 2)
  rw [eta] at ok
  simpa only [slot, start, accepted, attempts, admitted, q.1, q.2.1, q.2.2] using ok

private theorem final_segment (H : Nat) (s : S) (h : History) (t : Nat)
    (q : Quiet s) (finish : h.length + (t+1) = H) :
    law.total (fun X => accepted (drive (lastOnly H) X s h (t+1))) = 32 ∧
    law.total (fun X => attempts (drive (lastOnly H) X s h (t+1))) = 80 := by
  induction t generalizing s h with
  | zero =>
    have eq (X : M) : drive (lastOnly H) X s h 1 = slot s ⟨s.old,X⟩ := by
      simp [drive, lastOnly, finish]
    simp only [eq]
    have a := law.total_congr (fun X _ => (final_slot s X q).1)
    have b := law.total_congr (fun X _ => (final_slot s X q).2)
    rw [Law.total_const, mass] at a
    rw [Law.total_add, Law.total_const, mass, half] at b
    exact ⟨a,b⟩
  | succ t ih =>
    have step (X : M) : drive (lastOnly H) X s h (t+2) =
        drive (lastOnly H) X (swap s) ((s.old,s.q)::h) (t+1) := by
      rw [drive, empty_swap H s h q (by omega)]
    simp only [step]
    exact ih _ _ q (by simp only [List.length_cons]; omega)

private theorem last_blocks (H : Nat) (s : S) (h : History) (ts : List Nat) (t : Nat)
    (q : Quiet s) (finish : h.length + ts.sum + (t+1) = H) :
    total (lastOnly H) accepted (ts ++ [t+1]) s h = 32^ts.length * 32 ∧
    total (lastOnly H) attempts (ts ++ [t+1]) s h = 32^ts.length * 80 := by
  induction ts generalizing s h with
  | nil =>
    simp only [List.sum_nil, Nat.add_zero] at finish
    simpa only [List.nil_append, total, List.length_nil, Nat.pow_zero, Nat.one_mul]
      using final_segment H s h t q finish
  | cons k ts ih =>
    rw [List.sum_cons] at finish
    have next (X : M) := ih (drive (lastOnly H) X s h k) (remember (lastOnly H) X s h k)
      (untouched H s h k q (by omega) X) (by rw [remember_length]; omega)
    have a := law.total_congr (fun X _ => (next X).1)
    have b := law.total_congr (fun X _ => (next X).2)
    rw [Law.total_const, mass] at a b
    simp only [List.cons_append, total, List.length_cons, Nat.pow_succ]
    rw [a,b]
    simp only [Nat.mul_left_comm 32 (32 ^ ts.length), Nat.mul_assoc, and_self]

/-- The last segment is nonempty. The rule uses no segment boundaries. -/
theorem attained (b : A) (ts : List Nat) (t : Nat) :
    let π := lastOnly (ts.sum + (t+1))
    total π accepted (ts ++ [t+1]) (start b) [] = 32^ts.length * 32 ∧
    total π attempts (ts ++ [t+1]) (start b) [] = 32^ts.length * 80 :=
  last_blocks _ _ _ _ _ ⟨rfl,rfl,rfl⟩ (by simp)

end Routing.RatioFloor

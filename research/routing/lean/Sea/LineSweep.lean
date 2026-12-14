import Sea.LineReady
import Sea.Saturation

/-!
A deterministic schedule for a warm line. Start each sweep internally
stable. After admission the one excess unit can only move to the right.
After a live exit the one vacancy can only move to the left. In both
cases all previously traversed queues have their original occupancies.
A sweep stops as soon as the moving unit or vacancy has no legal hop.
The final state is then stable, so polling any remaining edges is idle.
-/

namespace Pressure.Line.Sweep

variable {L : Nat} {q : Q (Fin L)}

def forward (q : Q (Fin L)) (i : Fin L) : Q (Fin L) :=
  if more : i.val + 1 < L then
    let j : Fin L := ⟨i.val + 1, more⟩
    if q j < q i then forward q j else inc q i
  else inc q i
termination_by L - i.val
decreasing_by simp_wf; omega

def backward (q : Q (Fin L)) (i : Fin L) : Q (Fin L) :=
  if more : 0 < i.val then
    let j : Fin L := ⟨i.val - 1, by omega⟩
    if q i < q j then backward q j else dec q i
  else dec q i
termination_by i.val
decreasing_by simp_wf; omega

private theorem end_forward (v : Below q (net L).cap) (s : Stable (net L) false q)
    {i : Fin L} (stop : ∀ j : Fin L, i.val + 1 = j.val → q i ≤ q j) :
    Stable (net L) false (inc q i) := by
  apply stable_iff.mpr
  refine ⟨?_, by simp⟩
  intro u w h e _
  obtain ⟨adj, gap⟩ := e
  have bound := slope v s adj
  by_cases at_i : u = i
  · subst u
    have := stop w adj
    simp only [inc, ↓reduceIte]
    split <;> omega
  · simp only [inc, if_neg at_i]
    split <;> omega

private theorem end_backward (v : Below q (net L).cap) (s : Stable (net L) false q)
    {i : Fin L} (stop : ∀ j : Fin L, j.val + 1 = i.val → q j ≤ q i) :
    Stable (net L) false (dec q i) := by
  apply stable_iff.mpr
  refine ⟨?_, by simp⟩
  intro u w h e _
  obtain ⟨adj, gap⟩ := e
  have bound := slope v s adj
  by_cases at_i : w = i
  · subst w
    have := stop u adj
    simp only [dec, ↓reduceIte]
    split <;> omega
  · simp only [dec, if_neg at_i]
    split <;> omega

private theorem push (v : Below q (net L).cap) {i j : Fin L}
    (adj : i.val + 1 = j.val) (go : q j < q i) :
    Step (net L) false (inc q i) (inc q j) := by
  have ne : j ≠ i := by intro same; subst j; omega
  have space : inc q i j < (net L).cap j := by
    rw [show inc q i j = q j by simp [inc, ne]]
    exact Nat.lt_of_lt_of_le go (v i)
  have gate : inc q i j + 1 < inc q i i := by
    simp only [inc, if_neg ne, ↓reduceIte]
    omega
  have step := Step.hop (G := net L) (live := false) (u := i) (v := j)
    (h := 1) ⟨adj, rfl⟩ space gate
  have restore : dec (inc q i) i = q := by
    funext k
    by_cases same : k = i <;> simp [dec, inc, same]
  rwa [restore] at step

private theorem pull (v : Below q (net L).cap) {i j : Fin L} (occupied : 0 < q i)
    (adj : j.val + 1 = i.val) (go : q i < q j) :
    Step (net L) true (dec q i) (dec q j) := by
  have ne : j ≠ i := by intro same; subst j; omega
  have space : dec q i i < (net L).cap i := by
    have := v i
    simp only [dec, ↓reduceIte]
    omega
  have gate : dec q i i + 1 < dec q i j := by
    simp only [dec, if_neg ne, ↓reduceIte]
    omega
  have step := Step.hop (G := net L) (live := true) (u := j) (v := i)
    (h := 1) ⟨adj, rfl⟩ space gate
  have restore : inc (dec (dec q i) j) i = dec q j := by
    funext k
    by_cases same : k = i
    · subst k
      simp only [inc, dec, if_neg (Ne.symm ne), ↓reduceIte]
      omega
    · simp [inc, dec, same]
  rwa [restore] at step

/-- The cursor increases by exactly one per hop. -/
theorem forward_run (v : Below q (net L).cap) (s : Stable (net L) false q) (i : Fin L) :
    Run (net L) false (inc q i) (forward q i) 0 ∧ Stable (net L) false (forward q i) := by
  rw [forward]
  split
  next more =>
    let j : Fin L := ⟨i.val+1, more⟩
    have adj : i.val + 1 = j.val := rfl
    change Run _ _ _ (if q j < q i then forward q j else inc q i) _ ∧
      Stable _ _ (if q j < q i then forward q j else inc q i)
    by_cases go : q j < q i
    · simp only [if_pos go]
      obtain ⟨run, stable⟩ := forward_run v s j
      have chain := Run.more (push v adj go) run
      rw [mass_inc, mass_inc, Nat.sub_self] at chain
      exact ⟨chain, stable⟩
    · simp only [if_neg go]
      refine ⟨.refl, end_forward v s ?_⟩
      intro k edge
      have eq : k = j := Fin.ext (by omega)
      exact eq.symm ▸ Nat.le_of_not_gt go
  next stop =>
    exact ⟨.refl, end_forward v s (by intro k edge; omega)⟩
termination_by L - i.val
decreasing_by omega

/-- The cursor decreases by exactly one per hop. No second exit is
polled during this sweep, even if it would already be eligible. -/
theorem backward_run (v : Below q (net L).cap) (s : Stable (net L) false q)
    (i : Fin L) (occupied : 0 < q i) :
    Run (net L) true (dec q i) (backward q i) 0 ∧ Stable (net L) false (backward q i) := by
  rw [backward]
  split
  next more =>
    let j : Fin L := ⟨i.val-1, by omega⟩
    have adj : j.val + 1 = i.val := by simp only [j]; omega
    change Run _ _ _ (if q i < q j then backward q j else dec q i) _ ∧
      Stable _ _ (if q i < q j then backward q j else dec q i)
    by_cases go : q i < q j
    · simp only [if_pos go]
      have pos : 0 < q j := by omega
      obtain ⟨run, stable⟩ := backward_run v s j pos
      have chain := Run.more (pull v occupied adj go) run
      have a := mass_dec (net L) occupied
      have b := mass_dec (net L) pos
      rw [show mass (net L) (dec q i) - mass (net L) (dec q j) = 0 by omega] at chain
      exact ⟨chain, stable⟩
    · simp only [if_neg go]
      refine ⟨.refl, end_backward v s ?_⟩
      intro k edge
      have eq : k = j := Fin.ext (by omega)
      exact eq.symm ▸ Nat.le_of_not_gt go
  next stop =>
    exact ⟨.refl, end_backward v s (by intro k edge; omega)⟩
termination_by i.val
decreasing_by omega

/-- One offer per blocked frame, sweeping away from the source.
The failed retry is a self-loop and thus leaves these occupancies intact. -/
def offers (hL : 2 ≤ L) : Nat → Q (Fin L)
  | 0 => B L
  | n+1 =>
    let q := offers hL n
    if q (source hL) < (net L).cap (source hL) then forward q (source hL) else q

/-- One outlet opportunity per live frame, followed by a reverse sweep. -/
def recover (hL : 2 ≤ L) (x : Q (Fin L)) : Nat → Q (Fin L)
  | 0 => x
  | n+1 =>
    let q := recover hL x n
    if 1 < q (last hL) then backward q (last hL) else q

private theorem append_offer {s : Fin L} {x y z : Q (Fin L)} {n : Nat}
    (left : Fill (net L) s x y n) (right : Fill (net L) s y z 1) :
    Fill (net L) s x z (n+1) := by
  induction left with
  | refl => exact right
  | add room _ ih => exact .add room (ih right)
  | move step _ ih => exact .move step (ih right)

private theorem append_exit {x y z : Q (Fin L)} {n : Nat}
    (left : Run (net L) true x y n) (right : Run (net L) true y z 1) :
    Run (net L) true x z (n+1) := by
  induction left with
  | refl => exact right
  | more step _ ih =>
    rw [Nat.add_assoc]
    exact .more step (ih right)

variable {n : Nat}

private theorem next_offer (hL : 2 ≤ L) (short : n < L*L)
    (past : Burst (net L) (source hL) (B L) n (offers hL n) n) :
    offers hL n (source hL) < (net L).cap (source hL) ∧
    Run (net L) false (inc (offers hL n) (source hL)) (offers hL (n+1)) 0 ∧
    Stable (net L) false (offers hL (n+1)) := by
  have v := past.fill.valid (B_valid L)
  have space : offers hL n (source hL) < (net L).cap (source hL) := by
    rcases Nat.eq_or_lt_of_le (v (source hL)) with full | room
    · have high := mass_mono (net L) (E_least hL v past.rested full)
      rw [past.fill.mass_eq, mass_gap] at high
      omega
    · exact room
  refine ⟨space, ?_⟩
  simp only [offers, if_pos space]
  exact forward_run v past.rested (source hL)

theorem burst_prefix (hL : 2 ≤ L) (within : n ≤ L*L) :
    Burst (net L) (source hL) (B L) n (offers hL n) n := by
  induction n with
  | zero => exact ⟨.refl, (B_stable L).internal, Nat.le_refl _, .inl rfl⟩
  | succ n ih =>
    have past := ih (by omega)
    obtain ⟨space, run, stable⟩ := next_offer hL within past
    exact ⟨append_offer past.fill (.add space (run.concat_fill .refl)), stable,
      Nat.le_refl _, .inl rfl⟩

/-- For all L² blocked frames there is room to admit the offer, and
the outlet is eligible to retry at the end of that very frame. -/
theorem each_offer (hL : 2 ≤ L) (short : n < L*L) :
    offers hL n (source hL) < (net L).cap (source hL) ∧
    Run (net L) false (inc (offers hL n) (source hL)) (offers hL (n+1)) 0 ∧
    1 < offers hL (n+1) (last hL) := by
  obtain ⟨space,run,_⟩ := next_offer hL short (burst_prefix _ (by omega))
  have next := burst_prefix hL (n := n+1) short
  refine ⟨space, run, outlet_ready hL (next.fill.valid (B_valid L)) next.rested ?_⟩
  rw [next.fill.mass_eq]
  omega

/-- A failed blocked poll consumes one attempt if its pressure gate is
open. No failed poll alters the occupancy used by the following frame. -/
def failed (hL : 2 ≤ L) : Nat → Nat
  | 0 => 0
  | n+1 => failed hL n + if 1 < offers hL (n+1) (last hL) then 1 else 0

theorem failed_eq (hL : 2 ≤ L) (within : n ≤ L*L) : failed hL n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ready := (each_offer hL (n := n) within).2.2
    rw [failed, if_pos ready, ih (by omega)]

theorem offers_end (hL : 2 ≤ L) : offers hL (L*L) = E L := by
  have filled := (burst_prefix hL (Nat.le_refl _)).fill
  have up := filled.upper (E_stable L) (E_full hL) (B_le_E L)
  exact eq_of_mass (net L) up (filled.mass_eq.trans (mass_gap L).symm)

theorem warm_burst (hL : 2 ≤ L) :
    Fill (net L) (source hL) (B L) (E L) (L*L) := by
  rw [← offers_end hL]
  exact (burst_prefix hL (Nat.le_refl _)).fill

variable {x : Q (Fin L)}

private theorem next_exit (hL : 2 ≤ L) (v : Below x (net L).cap)
    (short : mass (net L) (B L) + n < mass (net L) x)
    (past : Run (net L) true x (recover hL x n) n)
    (stable : Stable (net L) false (recover hL x n)) :
    1 < recover hL x n (last hL) ∧
    Run (net L) true (recover hL x n) (recover hL x (n+1)) 1 ∧
    Stable (net L) false (recover hL x (n+1)) := by
  have v' := past.upper (stable_cap _) v
  have total := run_mass past
  have ready := outlet_ready hL v' stable (by omega)
  have port : (net L).outlet (last hL) 1 := ⟨by simp only [last]; omega, rfl⟩
  have pos : 0 < recover hL x n (last hL) := by omega
  obtain ⟨run,done⟩ := backward_run v' stable (last hL) pos
  have combined := Run.more (.out rfl port ready) run
  have drop := mass_dec (net L) pos
  rw [show mass (net L) (recover hL x n) -
    mass (net L) (dec (recover hL x n) (last hL)) = 1 by omega] at combined
  simp only [recover, if_pos ready]
  exact ⟨ready, combined, done⟩

theorem recovery_prefix (hL : 2 ≤ L) (v : Below x (net L).cap)
    (s : Stable (net L) false x) (within : mass (net L) (B L) + n ≤ mass (net L) x) :
    Run (net L) true x (recover hL x n) n ∧ Stable (net L) false (recover hL x n) := by
  induction n with
  | zero => exact ⟨.refl, s⟩
  | succ n ih =>
    obtain ⟨run,st⟩ := ih (by omega)
    obtain ⟨_,extra,done⟩ := next_exit hL v (by omega) run st
    exact ⟨append_exit run extra, done⟩

/-- When recovery starts at E the terminal gate allows one delivery
in each of the first L² frames, with no empty or gate-blocked polls. -/
theorem each_exit (hL : 2 ≤ L) (short : n < L*L) :
    1 < recover hL (E L) n (last hL) ∧
    Run (net L) true (recover hL (E L) n) (recover hL (E L) (n+1)) 1 := by
  have remaining : mass (net L) (B L) + n < mass (net L) (E L) := by
    rw [mass_gap]
    omega
  obtain ⟨run,st⟩ := recovery_prefix hL (E_valid L) (E_stable L) (Nat.le_of_lt remaining)
  obtain ⟨ready,extra,_⟩ := next_exit hL (E_valid L) remaining run st
  exact ⟨ready,extra⟩

/-- The same schedule returns every shorter warm burst in exactly as
many frames as accepted offers. This concerns occupancy, not packet age. -/
theorem recover_offers (hL : 2 ≤ L) (within : n ≤ L*L) :
    recover hL (offers hL n) n = B L := by
  have past := burst_prefix hL within
  have total := past.fill.mass_eq
  have lower := past.fill.lower (B_stable L).internal (.refl _)
  have run := (recovery_prefix hL (past.fill.valid (B_valid L)) past.rested
    (Nat.le_of_eq total.symm)).1
  have eq := run_mass run
  exact (eq_of_mass (net L) (run.lower (B_stable L) lower) (by omega)).symm

theorem recovery_end (hL : 2 ≤ L) : recover hL (E L) (L*L) = B L := by
  rw [← offers_end hL]
  exact recover_offers hL (Nat.le_refl _)

theorem warm_recovery (hL : 2 ≤ L) :
    Run (net L) true (E L) (B L) (L*L) := by
  rw [← recovery_end hL]
  exact (recovery_prefix hL (E_valid L) (E_stable L) (Nat.le_of_eq (mass_gap L).symm)).1

end Pressure.Line.Sweep

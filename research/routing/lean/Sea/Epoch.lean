import Std

/-!
# Held commands on parallel unit-buffer relays

Every slot has one offer. A change consumes it. Otherwise the first hop
succeeds and a full relay rejects the new packet. All occupied relays try
their exits after admission, including during installation.

The slot tape is arbitrary. A held tape repeats a pair of lane and live mask
for L slots. All formulas use natural counts before averaging over any law.
-/

namespace Routing.Epoch

abbrev Mask (n : Nat) := Fin n → Bool

variable {n L : Nat}

def pop (q : Mask n) : Nat := (List.finRange n).countP q

theorem pop_le (q : Mask n) : pop q ≤ n := by
  simpa only [List.length_finRange] using
    (List.countP_le_length (p := q) (l := List.finRange n))

@[simp] theorem pop_zero : pop (n := n) (fun _ => false) = 0 := by
  simp [pop]

private theorem pop_succ (q : Mask (n+1)) :
    pop q = pop (fun i : Fin n => q i.succ) + (q 0).toNat := by
  cases h : q 0 <;> simp [pop, List.finRange_succ, List.countP_cons,
    List.countP_map, Function.comp_def, h]

/-- Attempting a first hop to a full relay leaves the old resident in place. -/
def fill (q : Mask n) (i : Fin n) : Mask n :=
  fun j => q j || decide (j = i)

theorem pop_fill (q : Mask n) (i : Fin n) :
    pop (fill q i) + (q i).toNat = pop q + 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [pop_succ, pop_succ q]
    cases i using Fin.cases with
    | zero => simp [fill, Fin.succ_ne_zero]; omega
    | succ i =>
      have h := ih (fun j => q j.succ) i
      unfold fill at h ⊢
      simp [Ne.symm (Fin.succ_ne_zero i)] at h ⊢
      omega

/-- Terminal occupancy after a hold of at least two slots. -/
def residue (q : Mask n) (i : Fin n) (X : Mask n) : Mask n :=
  fun j => (q j || decide (j = i)) && !X j

/-- One compulsory block cost, one unit for a full target and one unit
for a change to an empty live target. The latter two are disjoint. -/
def charge (L : Nat) (q : Mask n) (b i : Fin n) (X : Mask n) : Nat :=
  (L-1) * (!X i).toNat + (q i).toNat +
    (if b ≠ i ∧ q i = false ∧ X i = true then 1 else 0)

theorem charge_lower (L : Nat) (q : Mask n) (b i : Fin n) (X : Mask n) :
    (L-1) * (!X i).toNat ≤ charge L q b i X := by
  unfold charge
  omega

theorem charge_empty (hL : 2 ≤ L) (q : Mask n) (b i : Fin n) :
    charge L q b i (fun _ => false) + pop (residue q i (fun _ => false)) =
      L + pop q := by
  have h := pop_fill q i
  unfold residue
  unfold fill at h
  simp [charge]
  omega

/-! ## Slot-level replay and recovery -/

structure Event (n : Nat) where
  lane : Fin n
  live : Mask n

@[ext] structure State (n : Nat) where
  old : Fin n
  q : Mask n
  setup : Nat := 0
  rejected : Nat := 0
  failed : Nat := 0
  delivered : Nat := 0
  attempts : Nat := 0

def start (b : Fin n) : State n := ⟨b, fun _ => false, 0, 0, 0, 0, 0⟩

def State.loss (s : State n) := s.setup + s.rejected

def toll (b i : Fin n) : Nat := if b = i then 0 else 1

def admitted (s : State n) (e : Event n) : Mask n :=
  if s.old = e.lane then fill s.q e.lane else s.q

/-- A full target still costs a first hop when staying. Every occupied
relay gets an exit attempt on every slot, even during installation. -/
def slot (s : State n) (e : Event n) : State n :=
  let p := admitted s e
  let r := fun j => p j && !e.live j
  { old := e.lane
    q := r
    setup := s.setup + toll s.old e.lane
    rejected := s.rejected + (if s.old = e.lane then (s.q e.lane).toNat else 0)
    failed := s.failed + pop r
    delivered := s.delivered + pop (fun j => p j && e.live j)
    attempts := s.attempts + (if s.old = e.lane then 1 else 0) + pop p }

theorem slot_loss (s : State n) (e : Event n) :
    (slot s e).loss = s.loss + (if s.old = e.lane then (s.q e.lane).toNat else 1) := by
  by_cases h : s.old = e.lane <;> simp [slot, State.loss, toll, h] <;> omega

theorem slot_loss_le (s : State n) (e : Event n) : (slot s e).loss ≤ s.loss + 1 := by
  rw [slot_loss]
  cases h : s.q e.lane <;> simp [h] <;> split <;> omega

theorem pop_split (q X : Mask n) :
    pop (fun i => q i && X i) + pop (fun i => q i && !X i) = pop q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pop_succ, pop_succ (fun i => q i && !X i), pop_succ q]
    have h := ih (fun j => q j.succ) (fun j => X j.succ)
    cases hx : X 0 <;> simp [hx] <;> omega

def run (s : State n) (t : List (Event n)) : State n := t.foldl slot s

/-- The balances are additive across arbitrary boundaries with packets in flight. -/
def Balance (s z : State n) (slots : Nat) : Prop :=
  z.delivered + z.loss + pop z.q = s.delivered + s.loss + pop s.q + slots ∧
  z.attempts + z.setup + s.delivered + s.failed =
    s.attempts + slots + s.setup + z.delivered + z.failed

theorem slot_balance (s : State n) (e : Event n) : Balance s (slot s e) 1 := by
  have split := pop_split (admitted s e) e.live
  have add : pop (admitted s e) + (if s.old = e.lane then (s.q e.lane).toNat else 1) =
      pop s.q + 1 := by
    by_cases h : s.old = e.lane
    · simpa only [admitted, h, if_true] using pop_fill s.q e.lane
    · simp [admitted, h]
  unfold Balance
  rw [slot_loss]
  simp only [slot, toll]
  by_cases h : s.old = e.lane <;> simp only [h, if_true, if_false] at add ⊢ <;> omega

theorem run_balance (s : State n) (t : List (Event n)) :
    Balance s (run s t) t.length := by
  induction t generalizing s with
  | nil => simp [Balance, run]
  | cons e t ih =>
    have h := slot_balance s e
    have k := ih (slot s e)
    change Balance s (run (slot s e) t) (t.length + 1)
    unfold Balance at *
    omega

/-- Recovery adds one delivery and one attempt per resident. -/
def recover (s : State n) : State n :=
  { s with q := fun _ => false, delivered := s.delivered + pop s.q,
           attempts := s.attempts + pop s.q }

theorem recovered_counts (b : Fin n) (t : List (Event n)) :
    let z := recover (run (start b) t)
    z.delivered + z.loss = t.length ∧
    z.attempts = 2 * z.delivered + z.rejected + z.failed := by
  have h := run_balance (start b) t
  simp only [Balance, recover, State.loss, start, pop_zero] at h ⊢
  omega

/-! ## Compression of a single hold -/

def block (L : Nat) (s : State n) (e : Event n) : State n :=
  run s (List.replicate L e)

theorem block_succ (k : Nat) (s : State n) (e : Event n) :
    block (k+1) s e = slot (block k s e) e := by
  simp [block, run, List.replicate_succ', List.foldl_append]

private theorem double_q (s : State n) (e : Event n) :
    (slot (slot s e) e).q = residue s.q e.lane e.live := by
  funext j
  by_cases paid : s.old = e.lane <;> by_cases same : j = e.lane <;>
    cases h : e.live j <;> simp [slot, admitted, fill, residue, paid, same, h] at *

private theorem double_loss (s : State n) (e : Event n) :
    (slot (slot s e) e).loss = s.loss + charge 2 s.q s.old e.lane e.live := by
  rw [slot_loss, slot_loss]
  by_cases paid : s.old = e.lane <;> cases hq : s.q e.lane <;> cases hx : e.live e.lane <;>
    simp [slot, admitted, fill, charge, paid, hq, hx] <;> omega

private theorem fixed_q (s z : State n) (e : Event n)
    (old : z.old = e.lane) (q : z.q = residue s.q e.lane e.live) :
    (slot z e).q = residue s.q e.lane e.live := by
  funext j
  by_cases same : j = e.lane <;> simp [slot, admitted, fill, residue, old, q, same]

private theorem block_stats (k : Nat) (s : State n) (e : Event n) :
    let z := block (k+2) s e
    let r := residue s.q e.lane e.live
    z.old = e.lane ∧ z.q = r ∧
    z.setup = s.setup + toll s.old e.lane ∧
    z.loss = s.loss + charge (k+2) s.q s.old e.lane e.live ∧
    z.failed = s.failed + pop (slot s e).q + (k+1) * pop r := by
  induction k with
  | zero =>
    refine ⟨rfl, double_q s e, ?_, double_loss s e, ?_⟩
    · change s.setup + toll s.old e.lane + toll e.lane e.lane = _
      simp [toll]
    · change s.failed + pop (slot s e).q + pop (slot (slot s e) e).q = _
      rw [double_q]
      simp
  | succ k ih =>
    obtain ⟨old,q,a,d,f⟩ := ih
    let z := block (k+2) s e
    have q' := fixed_q s z e old q
    rw [show k.succ + 2 = (k+2) + 1 from rfl, block_succ]
    refine ⟨rfl, q', ?_, ?_, ?_⟩
    · change z.setup + toll z.old e.lane = _
      rw [show z.old = e.lane from old]
      simpa [toll] using a
    · rw [slot_loss, if_pos old, q, d]
      simp [residue, charge, Nat.succ_mul]
      omega
    · change z.failed + pop (slot z e).q = _
      rw [show z.failed = _ from f, q', Nat.succ_mul (k+1) (pop _)]
      omega

/-- The first slot may be setup. Each remaining slot ends with the same
resident set, whose cardinality is exactly that slot's failed-attempt count. -/
def failures (L : Nat) (s : State n) (e : Event n) : Nat :=
  pop (fun j => admitted s e j && !e.live j) +
    (L-1) * pop (residue s.q e.lane e.live)

/-- Closed form with no loop over the slots in a hold. -/
def epoch (L : Nat) (s : State n) (e : Event n) : State n :=
  let r := residue s.q e.lane e.live
  let d := charge L s.q s.old e.lane e.live
  let a := toll s.old e.lane
  let f := failures L s e
  let y := pop s.q + L - (d + pop r)
  { old := e.lane, q := r
    setup := s.setup + a
    rejected := s.rejected + (d - a)
    failed := s.failed + f
    delivered := s.delivered + y
    attempts := s.attempts + (L - a) + y + f }

private theorem run_mono (s : State n) (t : List (Event n)) :
    s.rejected ≤ (run s t).rejected ∧ s.delivered ≤ (run s t).delivered := by
  induction t generalizing s with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons e t ih =>
    obtain ⟨r,y⟩ := ih (slot s e)
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) r, Nat.le_trans (Nat.le_add_right _ _) y⟩

theorem block_eq_epoch (hL : 2 ≤ L) (s : State n) (e : Event n) :
    block L s e = epoch L s e := by
  let z := block L s e
  have h : Balance s z L := by
    simpa only [List.length_replicate] using run_balance s (List.replicate L e)
  have mono : s.rejected ≤ z.rejected ∧ s.delivered ≤ z.delivered :=
    run_mono s (List.replicate L e)
  have stats : z.old = e.lane ∧ z.q = residue s.q e.lane e.live ∧
      z.setup = s.setup + toll s.old e.lane ∧
      z.loss = s.loss + charge L s.q s.old e.lane e.live ∧
      z.failed = s.failed + failures L s e := by
    unfold z
    rw [show L = L - 2 + 2 by omega]
    obtain ⟨old,q,a,d,f⟩ := block_stats (L-2) s e
    refine ⟨old,q,a,d,?_⟩
    rw [f, Nat.add_assoc]
    rfl
  obtain ⟨old,q,a,d,f⟩ := stats
  have ha : toll s.old e.lane ≤ 1 := by unfold toll; split <;> omega
  unfold Balance State.loss at h
  unfold State.loss at d
  rw [q] at h
  change z = epoch L s e
  apply State.ext old q a _ f <;> simp only [epoch] <;> omega

theorem block_loss (hL : 2 ≤ L) (s : State n) (e : Event n) :
    (block L s e).loss = s.loss + charge L s.q s.old e.lane e.live := by
  rw [show L = L - 2 + 2 by omega]
  exact (block_stats (L-2) s e).2.2.2.1

theorem epoch_loss (hL : 2 ≤ L) (s : State n) (e : Event n) :
    (epoch L s e).loss = s.loss + charge L s.q s.old e.lane e.live := by
  rw [← block_eq_epoch hL, block_loss hL]

/-! ## Exact arbitrary-horizon tape and pathwise lower bound -/

def expand (L : Nat) (t : List (Event n)) : List (Event n) :=
  t.flatMap (List.replicate L)

def replay (L : Nat) (s : State n) (t : List (Event n)) : State n :=
  t.foldl (epoch L) s

theorem expand_length (L : Nat) (t : List (Event n)) :
    (expand L t).length = L * t.length := by
  induction t with
  | nil => simp [expand]
  | cons e t ih =>
    simp only [expand, List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_cons, Nat.mul_succ] at ih ⊢
    omega

/-- Replace the entire physical replay, including its counters and final state. -/
theorem run_expand (hL : 2 ≤ L) (s : State n) (t : List (Event n)) :
    run s (expand L t) = replay L s t := by
  induction t generalizing s with
  | nil => rfl
  | cons e t ih =>
    simp only [expand, run, List.flatMap_cons, List.foldl_append]
    change run (block L s e) (expand L t) = replay L (epoch L s e) t
    rw [block_eq_epoch hL, ih]

theorem replay_counts (hL : 2 ≤ L) (b : Fin n) (t : List (Event n)) :
    let z := recover (replay L (start b) t)
    z.delivered + z.loss = L * t.length ∧
    z.attempts = 2 * z.delivered + z.rejected + z.failed := by
  simpa only [run_expand hL, expand_length] using recovered_counts b (expand L t)

def blocked (t : List (Event n)) : Nat :=
  (t.map (fun e => (!e.live e.lane).toNat)).sum

/-- Full selections and changes to empty live lanes, evaluated before entry. -/
def extra (b : Fin n) (q : Mask n) : List (Event n) → Nat
  | [] => 0
  | e :: t =>
    (q e.lane).toNat +
      (if b ≠ e.lane ∧ q e.lane = false ∧ e.live e.lane = true then 1 else 0) +
      extra e.lane (residue q e.lane e.live) t

theorem replay_loss (hL : 2 ≤ L) (s : State n) (t : List (Event n)) :
    (replay L s t).loss = s.loss + (L-1) * blocked t + extra s.old s.q t := by
  induction t generalizing s with
  | nil => simp [replay, extra, blocked]
  | cons e t ih =>
    change (replay L (epoch L s e) t).loss = _
    rw [ih, epoch_loss hL, extra]
    simp only [blocked, List.map_cons, List.sum_cons, Nat.mul_add, charge, epoch]
    omega

theorem run_held_lower (hL : 2 ≤ L) (s : State n) (t : List (Event n)) :
    s.loss + (L-1) * blocked t ≤ (run s (expand L t)).loss := by
  rw [run_expand hL, replay_loss hL]
  exact Nat.le_add_right _ _

/-- Nonnegative integer masses may be restricted to any observation cell.
No assumption on how the tape is chosen is needed for the lower bound. -/
theorem weighted_lower {W : Type} (hL : 2 ≤ L) (s : State n) (ws : List W)
    (w : W → Nat) (trace : W → List (Event n)) :
    (L-1) * (ws.map (fun x => w x * blocked (trace x))).sum ≤
      (ws.map (fun x => w x * (run s (expand L (trace x))).loss)).sum := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_left_comm (L-1) (w x)]
    apply Nat.add_le_add _ ih
    apply Nat.mul_le_mul_left
    have := run_held_lower hL s (trace x)
    omega

/-! ## The frozen channel

At persistence one, reports from the monitoring epochs reveal the entire
mask at the first boundary. Arbitrary open-loop choices conditional on that
mask are feasible. No policy can improve the minimum on any one mask.
-/

def frozen (L : Nat) (s : State n) (X : Mask n) (cs : List (Fin n)) :=
  replay L s (cs.map (fun i => ⟨i,X⟩))

theorem frozen_cons (L : Nat) (s : State n) (X : Mask n) (i : Fin n) (cs : List (Fin n)) :
    frozen L s X (i :: cs) = frozen L (epoch L s ⟨i,X⟩) X cs := rfl

theorem frozen_empty (hL : 2 ≤ L) (s : State n) (cs : List (Fin n)) :
    let z := frozen L s (fun _ => false) cs
    z.loss + pop z.q = s.loss + pop s.q + L * cs.length ∧
    pop z.q ≤ pop s.q + cs.length := by
  induction cs generalizing s with
  | nil => simp [frozen, replay]
  | cons i cs ih =>
    rw [frozen_cons]
    let e : Event n := ⟨i, fun _ => false⟩
    obtain ⟨h,p⟩ := ih (epoch L s e)
    have d := epoch_loss hL s e
    have c : charge L s.q s.old e.lane e.live + pop (epoch L s e).q = L + pop s.q :=
      charge_empty hL s.q s.old i
    have low : L-1 ≤ charge L s.q s.old e.lane e.live := by
      simpa [e] using charge_lower L s.q s.old i (fun _ => false)
    rw [List.length_cons, Nat.mul_succ]
    dsimp only [e] at h p d c low
    omega

private theorem fill_best (s : State n) :
    ∃ i, pop (residue s.q i (fun _ => false)) = min n (pop s.q + 1) := by
  have same (i : Fin n) : residue s.q i (fun _ => false) = fill s.q i := by
    funext j
    simp [residue, fill]
  by_cases h : ∃ i, s.q i = false
  · obtain ⟨i,hi⟩ := h
    refine ⟨i, ?_⟩
    rw [same]
    have eq := pop_fill s.q i
    have bound := pop_le (fill s.q i)
    simp [hi] at eq
    omega
  · have full : s.q = fun _ => true := by
      funext j
      cases hj : s.q j
      · exact False.elim (h ⟨j,hj⟩)
      · rfl
    refine ⟨s.old, ?_⟩
    rw [same]
    have eq := pop_fill s.q s.old
    rw [full] at eq ⊢
    simp [pop] at eq ⊢
    omega

private theorem saturates (L E : Nat) (s : State n) :
    ∃ cs, cs.length = E ∧
      pop (frozen L s (fun _ => false) cs).q = min n (pop s.q + E) := by
  induction E generalizing s with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    simp [frozen, replay, Nat.min_eq_right (pop_le s.q)]
  | succ E ih =>
    obtain ⟨i,hi⟩ := fill_best s
    let z := epoch L s ⟨i,fun _ => false⟩
    have hz : pop z.q = min n (pop s.q + 1) := hi
    obtain ⟨cs,len,endq⟩ := ih z
    refine ⟨i :: cs, by simp [len], ?_⟩
    rw [frozen_cons]
    change pop (frozen L z (fun _ => false) cs).q = _
    rw [endq, hz]
    omega

private theorem repeat_live (hL : 2 ≤ L) (E : Nat) (s : State n) (X : Mask n)
    (i : Fin n) (hi : X i = true) (hq : s.q i = false) :
    (frozen L s X (List.replicate (E+1) i)).loss = s.loss + toll s.old i := by
  have first (u : State n) (empty : u.q i = false) :
      (epoch L u ⟨i,X⟩).loss = u.loss + toll u.old i := by
    rw [epoch_loss hL]
    by_cases b : u.old = i <;> simp [charge, toll, b, hi, empty]
  induction E generalizing s with
  | zero => exact first s hq
  | succ E ih =>
    rw [List.replicate_succ, frozen_cons, ih _ (by simp [epoch, residue, hi]), first s hq]
    simp [epoch, toll]

theorem pop_pos (X : Mask n) : 0 < pop X ↔ ∃ i, X i = true := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := List.countP_pos_iff.mp h
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      rw [pop_succ]
      cases i using Fin.cases with
      | zero => simp [hi]
      | succ i =>
        have := ih (fun j => X j.succ) i hi
        omega

def frozenValue (L E : Nat) (b : Fin n) (X : Mask n) : Nat :=
  if E = 0 ∨ X b = true then 0
  else if 0 < pop X then 1 else L * E - min n E

theorem frozen_lower (hL : 2 ≤ L) (b : Fin n) (X : Mask n) (cs : List (Fin n)) :
    frozenValue L cs.length b X ≤ (frozen L (start b) X cs).loss := by
  unfold frozenValue
  split
  · exact Nat.zero_le _
  · rename_i h
    split
    · cases cs with
      | nil => exact False.elim (h (Or.inl rfl))
      | cons i cs =>
        have hb : X b ≠ true := fun hb => h (Or.inr hb)
        have low : 1 ≤ charge L (start b).q (start b).old i X := by
          by_cases bi : b = i
          · subst i
            simp [charge, start, Bool.eq_false_iff.mpr hb]
            omega
          · cases hx : X i <;> simp [charge, start, bi, hx] <;> omega
        rw [frozen_cons]
        unfold frozen
        rw [replay_loss hL, epoch_loss hL]
        dsimp only
        omega
    · rename_i bad
      have hx : X = fun _ => false :=
        funext fun i => Bool.eq_false_iff.mpr (fun hi => bad ((pop_pos X).mpr ⟨i,hi⟩))
      subst X
      obtain ⟨eq, bound⟩ := frozen_empty hL (start b) cs
      have cap := pop_le (frozen L (start b) (fun _ => false) cs).q
      have empty : pop (start b).q = 0 := pop_zero
      omega

theorem frozen_attained (hL : 2 ≤ L) (E : Nat) (b : Fin n) (X : Mask n) :
    ∃ cs, cs.length = E ∧ (frozen L (start b) X cs).loss = frozenValue L E b X := by
  cases E with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ E =>
    by_cases h : X b = true
    · refine ⟨List.replicate (E+1) b, List.length_replicate, ?_⟩
      rw [repeat_live hL E _ _ _ h rfl]
      simp [frozenValue, h, toll, start, State.loss]
    by_cases good : ∃ i, X i = true
    · obtain ⟨i,hi⟩ := good
      have bi : b ≠ i := fun eq => h (eq.symm ▸ hi)
      refine ⟨List.replicate (E+1) i, List.length_replicate, ?_⟩
      rw [repeat_live hL E _ _ _ hi rfl]
      simp [frozenValue, h, (pop_pos X).mpr ⟨i,hi⟩, toll, bi, start, State.loss]
    · have hx : X = fun _ => false :=
        funext fun i => Bool.eq_false_iff.mpr (fun hi => good ⟨i,hi⟩)
      subst X
      obtain ⟨cs,len,p⟩ := saturates L (E+1) (start b)
      refine ⟨cs,len,?_⟩
      have eq := (frozen_empty hL (start b) cs).1
      rw [len] at eq
      have empty : pop (start b).q = 0 := pop_zero
      have init : (start b).loss = 0 := rfl
      simp only [frozenValue, Nat.succ_ne_zero, Bool.false_eq_true, or_self, if_false, pop_zero, Nat.lt_irrefl]
      omega

end Routing.Epoch

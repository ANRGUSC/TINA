import Sea.Line

/-!
One deterministic eager comparator on exactly the path of Sea.Line.
Each round offers one unit at the source, polls every edge in increasing
order, then polls the blocked outlet once. An occupied transmitter on an
internal link gives up its unit on ACK, even if the receiver discards it.
Blocked outlet attempts keep the unit. Live polls remove and deliver it.
Only occupied transmitters incur attempts. The live flush suffices at the
outlet alone because the interior is empty at every round boundary.
-/

namespace Pressure.Line

variable {L : Nat}

namespace Eager

structure Stats (L : Nat) where
  q : Q (Fin L)
  lost : Nat
  attempts : Nat
  delivered : Nat

def empty (L : Nat) : Stats L := ⟨fun _ => 0, 0, 0, 0⟩

def offer (hL : 2 ≤ L) (s : Stats L) : Stats L :=
  if s.q (source hL) < (net L).cap (source hL) then
    {s with q := inc s.q (source hL)}
  else {s with lost := s.lost + 1}

/-- The sender relinquishes the unit on either outcome of receiver admission. -/
def send (i j : Fin L) (s : Stats L) : Stats L :=
  if s.q i = 0 then s else
    let r := dec s.q i
    if r j < (net L).cap j then
      {s with q := inc r j, attempts := s.attempts + 1}
    else
      {s with q := r, lost := s.lost + 1, attempts := s.attempts + 1}

def poll (i : Fin L) (live : Bool) (s : Stats L) : Stats L :=
  if s.q i = 0 then s else
    if live then
      {s with q := dec s.q i, attempts := s.attempts + 1, delivered := s.delivered + 1}
    else {s with attempts := s.attempts + 1}

def sweep (i : Fin L) (s : Stats L) : Stats L :=
  if more : i.val + 1 < L then
    let j : Fin L := ⟨i.val + 1, more⟩
    sweep j (send i j s)
  else poll i false s
termination_by L - i.val
decreasing_by simp_wf; omega

def burst (hL : 2 ≤ L) : Nat → Stats L
  | 0 => empty L
  | n + 1 => sweep (source hL) (offer hL (burst hL n))

def flush (hL : 2 ≤ L) : Nat → Stats L → Stats L
  | 0, s => s
  | n + 1, s => flush hL n (poll (last hL) true s)

def period (hL : 2 ≤ L) : Stats L := flush hL (2 * L) (burst hL (L * L))

/-- State with b units at the final queue only. -/
def rest (hL : 2 ≤ L) (b d t y : Nat) : Stats L :=
  ⟨fun i => if i = last hL then b else 0, d, t, y⟩

private def parked (hL : 2 ≤ L) (n t : Nat) : Stats L :=
  rest hL (min n (2 * L)) (n - 2 * L) t 0

private def moving (hL : 2 ≤ L) (n t : Nat) (i : Fin L) : Stats L :=
  let s := parked hL n t
  {s with q := inc s.q i}

private theorem undo (q : Q (Fin L)) (i : Fin L) : dec (inc q i) i = q := by
  funext j
  by_cases same : j = i <;> simp [dec, inc, same]

private theorem offer_parked (hL : 2 ≤ L) (n t : Nat) :
    offer hL (parked hL n t) = moving hL n t (source hL) := by
  have ne : source hL ≠ last hL := by
    simp only [source, last, ne_eq, Fin.mk.injEq]
    omega
  unfold offer
  rw [if_pos]
  · rfl
  · change (if source hL = last hL then min n (2 * L) else 0) < 2 * L
    rw [if_neg ne]
    omega

private theorem send_interior (hL : 2 ≤ L) (n t : Nat) (i j : Fin L)
    (before : j ≠ last hL) :
    send i j (moving hL n t i) = moving hL n (t+1) j := by
  have nonempty : (moving hL n t i).q i ≠ 0 := by simp [moving, inc]
  have space : (parked hL n t).q j < (net L).cap j := by
    change (if j = last hL then min n (2 * L) else 0) < 2 * L
    rw [if_neg before]
    omega
  unfold send
  rw [if_neg nonempty]
  simp only [moving, undo, if_pos space]
  rfl

private theorem send_last (hL : 2 ≤ L) (n t : Nat) (i : Fin L) :
    send i (last hL) (moving hL n t i) = parked hL (n+1) (t+1) := by
  have nonempty : (moving hL n t i).q i ≠ 0 := by simp [moving, inc]
  unfold send
  rw [if_neg nonempty]
  simp only [moving, undo, parked, rest, ↓reduceIte]
  change (if min n (2 * L) < 2 * L then _ else _) = _
  split
  · have gain : min (n+1) (2*L) = min n (2*L) + 1 := by omega
    have d : n+1-2*L = n-2*L := by omega
    rw [gain, d]
    congr 1
    funext j
    by_cases same : j = last hL <;> simp [inc, same]
  · have flat : min (n+1) (2*L) = min n (2*L) := by omega
    have d : n+1-2*L = n-2*L + 1 := by omega
    rw [flat, d]

private theorem sweep_moving (hL : 2 ≤ L) (n t : Nat) (i : Fin L)
    (more : i.val + 1 < L) :
    sweep i (moving hL n t i) = parked hL (n+1) (t + (L - i.val)) := by
  let j : Fin L := ⟨i.val + 1, more⟩
  have adj : j.val = i.val + 1 := rfl
  rw [sweep, dif_pos more]
  change sweep j (send i j (moving hL n t i)) = _
  by_cases final : j = last hL
  · have endpt : (last hL).val + 1 = L := by simp only [last]; omega
    have used : t + (L - i.val) = t + 1 + 1 := by rw [final] at adj; omega
    have nonempty : (parked hL (n+1) (t+1)).q (last hL) ≠ 0 := by
      simp only [parked, rest, ↓reduceIte]
      omega
    rw [final, send_last, sweep, dif_neg (by omega), poll, if_neg nonempty, used]
    rfl
  · have more' : j.val + 1 < L := by
      have : j.val ≠ L-1 := fun e => final (Fin.ext e)
      omega
    have used : t+1+(L-j.val) = t+(L-i.val) := by omega
    rw [send_interior _ _ _ _ _ final, sweep_moving hL n (t+1) j more', used]
termination_by L - i.val
decreasing_by omega

/-- Every round ends with only the outlet queue occupied. All n offers
are sent across L-1 internal links and incur one failed outlet attempt. -/
theorem burst_eq (hL : 2 ≤ L) (n : Nat) :
    burst hL n = rest hL (min n (2 * L)) (n - 2 * L) (n * L) 0 := by
  change burst hL n = parked hL n (n * L)
  induction n with
  | zero =>
    simp only [burst, empty, parked, rest, Nat.zero_mul, Nat.zero_sub, Nat.zero_min,
      ite_self]
  | succ n ih =>
    have more : (source hL).val + 1 < L := by simp only [source]; omega
    rw [burst, ih, offer_parked, sweep_moving _ _ _ _ more, Nat.succ_mul]
    rfl

private theorem poll_rest (hL : 2 ≤ L) (b d t y : Nat) :
    poll (last hL) true (rest hL (b+1) d t y) = rest hL b d (t+1) (y+1) := by
  simp only [poll, rest, ↓reduceIte, Nat.succ_ne_zero]
  congr 1
  funext j
  by_cases same : j = last hL <;> simp [dec, same]

theorem flush_eq (hL : 2 ≤ L) (b d t y : Nat) :
    flush hL b (rest hL b d t y) = rest hL 0 d (t + b) (y + b) := by
  induction b generalizing t y with
  | zero => rfl
  | succ b ih =>
    rw [flush, poll_rest, ih]
    congr 1 <;> omega

theorem period_eq (hL : 2 ≤ L) :
    period hL = ⟨fun _ => 0, L*L - 2*L, L*L*L + 2*L, 2*L⟩ := by
  have saturated : 2 * L ≤ L * L := Nat.mul_le_mul_right L hL
  rw [period, burst_eq, Nat.min_eq_right saturated, flush_eq]
  simp [rest]

private theorem flush_add (hL : 2 ≤ L) (a b : Nat) (s : Stats L) :
    flush hL (a+b) s = flush hL b (flush hL a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add, flush]
  | succ a ih => rw [Nat.succ_add, flush, flush, ih]

private theorem flush_empty (hL : 2 ≤ L) (n : Nat) (s : Stats L)
    (done : s.q (last hL) = 0) : flush hL n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [flush, poll, if_pos done, ih]

/-- The pressure schedule uses L² live frames. Giving eager all L²
outlet polls has exactly the same cost and count as stopping after 2L. -/
theorem aligned_eq (hL : 2 ≤ L) :
    flush hL (L*L) (burst hL (L*L)) = period hL := by
  have enough : 2*L ≤ L*L := Nat.mul_le_mul_right L hL
  have split : L*L = 2*L + (L*L - 2*L) := (Nat.add_sub_of_le enough).symm
  conv => lhs; arg 2; rw [split]
  rw [flush_add]
  exact flush_empty hL _ (period hL) (by rw [period_eq])

end Eager

/-- The exact cost per eager delivery is (L²+2)/2. We use products,
so an odd L incurs no truncation and the denominator is positive. -/
theorem eager_cost (hL : 2 ≤ L) :
    0 < (Eager.period hL).delivered ∧
    2 * (Eager.period hL).attempts = (L*L+2) * (Eager.period hL).delivered := by
  rw [Eager.period_eq]
  change 0 < 2 * L ∧ 2 * (L*L*L + 2*L) = (L*L+2) * (2*L)
  refine ⟨by omega, ?_⟩
  rw [Nat.mul_left_comm (L*L+2) 2 L, Nat.add_mul]

/-- Compare L² pressure deliveries with the eager 2L. -/
theorem delivery_ratio_iff (hL : 2 ≤ L) (k : Nat) :
    k * (2*L) < L*L ↔ 2*k < L := by
  rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_lt_mul_right (by omega : 0 < L)]

/-- Compare eager attempts per delivery with the pressure cost L+1. -/
theorem cost_ratio_iff (hL : 2 ≤ L) (k : Nat) :
    k * (L+1) * (2*L) < L*L*L + 2*L ↔ 2*k < L := by
  rw [← Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm _ 2, ← Nat.mul_assoc,
    Nat.mul_lt_mul_right (by omega : 0 < L)]
  constructor
  · intro strict
    apply Nat.lt_of_not_ge
    intro no
    have low := Nat.mul_le_mul_right (L+1) no
    rw [Nat.mul_succ L] at low
    omega
  · intro room
    have high := Nat.mul_le_mul_right (L+1) (show 2*k+1 ≤ L from room)
    rw [Nat.succ_mul, Nat.mul_succ L] at high
    omega

theorem ratios_iff (hL : 2 ≤ L) (k : Nat) :
    (k * (2*L) < L*L ∧ k * (L+1) * (2*L) < L*L*L + 2*L) ↔ 2*k < L := by
  rw [delivery_ratio_iff hL, cost_ratio_iff hL, and_self]

/-- The same sharp threshold with raw counts from an eager execution
and L² pressure deliveries costing a total of L²(L+1) attempts. -/
theorem count_ratios_iff (hL : 2 ≤ L) (k : Nat) :
    (k * (Eager.period hL).delivered < L*L ∧
     k * (L*L*(L+1)) * (Eager.period hL).delivered < (Eager.period hL).attempts * (L*L)) ↔
      2*k < L := by
  have pos : 0 < L := by omega
  rw [Eager.period_eq]
  change (k * (2*L) < L*L ∧ k * (L*L*(L+1)) * (2*L) < (L*L*L + 2*L) * (L*L)) ↔ _
  rw [Nat.mul_comm (L*L) (L+1), ← Nat.mul_assoc k (L+1) (L*L),
    Nat.mul_right_comm _ (L*L) (2*L), Nat.mul_lt_mul_right (Nat.mul_pos pos pos)]
  exact ratios_iff hL k

theorem unbounded_ratios (k : Nat) :
    ∃ L : Nat, 2 ≤ L ∧ k * (2*L) < L*L ∧ k * (L+1) * (2*L) < L*L*L + 2*L := by
  have large : 2 ≤ 2*k+2 := by omega
  exact ⟨2*k+2, large, (ratios_iff large k).mpr (by omega)⟩

end Pressure.Line

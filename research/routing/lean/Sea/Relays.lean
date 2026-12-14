import Std

/-!
# A two-hop burst with one temporarily blocked relay

One successful first-hop transmission per burst slot precedes admission. A full
queue discards the new packet. Each nonempty relay then makes one second-hop
attempt in its own transmission opportunity. The working relay starts empty
and always drains that slot, so only the blocked queue needs representation.
Its failed attempts retain the head packet. Recovery serves one queued packet
per step, without further arrivals or failures.

The physical model assumes positive capacity. The hidden state is fixed
through the burst. Conditional on the information available to a stale sender,
the two possible blocked relays have unnormalised weights a ≤ b. All weighted
totals and ratio comparisons below use natural numbers.
-/

namespace Relay

inductive Side where
  | A
  | B
  deriving DecidableEq, Repr

open Side

structure State where
  queued : Nat := 0
  sent : Nat := 0
  dropped : Nat := 0
  delivered : Nat := 0
  failed : Nat := 0
  attempts : Nat := 0
  deriving Repr

def empty : State := {}

/-- The working relay's successful forwarding, if any, is counted here. -/
def forward (K : Nat) (blocked choice : Side) (s : State) : State :=
  if choice = blocked then
    if s.queued < K then
      { s with sent := s.sent + 1, attempts := s.attempts + 1, queued := s.queued + 1 }
    else
      { s with sent := s.sent + 1, attempts := s.attempts + 1, dropped := s.dropped + 1 }
  else
    { s with sent := s.sent + 1, attempts := s.attempts + 2, delivered := s.delivered + 1 }

/-- Every nonempty blocked queue retries, regardless of the first-hop choice. -/
def retry (s : State) : State :=
  if s.queued = 0 then s else { s with failed := s.failed + 1, attempts := s.attempts + 1 }

def slot (K : Nat) (blocked choice : Side) (s : State) : State :=
  retry (forward K blocked choice s)

def run (K : Nat) (blocked : Side) (s : State) : List Side → State
  | [] => s
  | c :: cs => run K blocked (slot K blocked c s) cs

def recover (s : State) : Nat → State
  | 0 => s
  | t + 1 =>
    if s.queued = 0 then s
    else
      recover { s with queued := s.queued - 1, attempts := s.attempts + 1,
                       delivered := s.delivered + 1 } t

def finish (K : Nat) (blocked : Side) (plan : List Side) : State :=
  let s := run K blocked empty plan
  recover s s.queued

def balanced (s : State) : Prop :=
  s.sent = s.queued + s.dropped + s.delivered ∧
  s.attempts = s.sent + s.delivered + s.failed

theorem slot_balanced (K : Nat) (i c : Side) (s : State) (h : balanced s) :
    balanced (slot K i c s) := by
  unfold balanced at *
  unfold slot forward
  split <;> (try split) <;> simp only [retry] <;> split <;> simp_all <;> omega

theorem run_accounting (K : Nat) (i : Side) (s : State) (cs : List Side)
    (h : balanced s) :
    balanced (run K i s cs) ∧ (run K i s cs).sent = s.sent + cs.length := by
  induction cs generalizing s with
  | nil => simp [run, h]
  | cons c cs ih =>
    have r := ih _ (slot_balanced K i c s h)
    have hsent : (slot K i c s).sent = s.sent + 1 := by
      unfold slot forward
      split <;> (try split) <;> simp only [retry] <;> split <;> rfl
    rw [run, List.length_cons]
    exact ⟨r.1, by rw [r.2, hsent]; omega⟩

/-- Exact burst occupancy and losses in either hidden state. -/
theorem run_queue (K : Nat) (i : Side) (s : State) (cs : List Side)
    (h : s.queued ≤ K) :
    (run K i s cs).queued = min K (s.queued + cs.count i) ∧
    (run K i s cs).dropped = s.dropped + (s.queued + cs.count i - K) := by
  induction cs generalizing s with
  | nil => simp [run]; omega
  | cons c cs ih =>
    have hs :
        (slot K i c s).queued = min K (s.queued + if c = i then 1 else 0) ∧
        (slot K i c s).dropped = s.dropped + (s.queued + (if c = i then 1 else 0) - K) := by
      unfold slot forward
      split <;> (try split) <;> simp only [retry] <;> split <;> simp_all <;> omega
    have r := ih (slot K i c s) (by omega)
    rw [run, r.1, r.2, List.count_cons]
    simp only [beq_iff_eq]
    omega

theorem recover_counts (s : State) (t : Nat) (h : s.queued ≤ t) :
    recover s t = { s with queued := 0, delivered := s.delivered + s.queued,
                           attempts := s.attempts + s.queued } := by
  induction t generalizing s with
  | zero =>
    have hz : s.queued = 0 := by omega
    cases s
    simp_all [recover]
  | succ t ih =>
    rw [recover]
    split
    · cases s; simp_all
    · rw [ih _ (by simp; omega)]
      simp only [State.mk.injEq, and_true, true_and]
      omega

theorem finish_counts (K : Nat) (i : Side) (cs : List Side) :
    let s := finish K i cs
    s.queued = 0 ∧ s.sent = cs.length ∧ s.dropped = cs.count i - K ∧
    s.delivered = cs.length - s.dropped ∧ s.attempts = cs.length + s.delivered + s.failed ∧
    s.failed = (run K i empty cs).failed := by
  have h := run_accounting K i empty cs (by simp [balanced, empty])
  have q := run_queue K i empty cs (by simp [empty])
  simp only [balanced, empty, Nat.zero_add] at h q
  simp only [finish, recover_counts _ _ (Nat.le_refl _), empty, and_true, true_and]
  omega

/-! ## Fresh routing observes only the two pre-admission queue lengths. -/

def queues (i : Side) (s : State) (j : Side) : Nat := if j = i then s.queued else 0

/-- Shortest queue with ties to A, for equal rates and link penalties. -/
def shortest (q : Side → Nat) : Side := if q A ≤ q B then A else B

theorem shortest_min (q : Side → Nat) :
    q (shortest q) = min (q A) (q B) := by
  unfold shortest
  split <;> omega

/-- There is always an empty eligible relay. -/
theorem shortest_eligible (K : Nat) (hK : 0 < K) (i : Side) (s : State) :
    queues i s (shortest (queues i s)) < K := by
  rw [shortest_min (queues i s)]
  cases i <;> simp [queues, hK]

def route (K : Nat) (i : Side) (s : State) : Nat → List Side
  | 0 => []
  | n + 1 =>
    let c := shortest (queues i s)
    c :: route K i (slot K i c s) n

/-- A trace specifies the routing sequence produced in each hidden state. -/
abbrev Trace := Side → List Side

def fresh (K n : Nat) : Trace := fun i => route K i empty n

/-- A fixed stale trace. The same choices are used in both hidden states. -/
def stale (cs : List Side) : Trace := fun _ => cs

theorem route_length (K : Nat) (i : Side) (s : State) (n : Nat) :
    (route K i s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [route, ih]

private theorem steady (K : Nat) (i : Side) (s : State) (n : Nat)
    (h : s.queued = if i = A then 1 else 0) :
    let t := run K i s (route K i s n)
    t.queued = s.queued ∧ t.dropped = s.dropped ∧ t.failed = s.failed + n * s.queued := by
  induction n generalizing s with
  | zero => simp [route, run]
  | succ n ih =>
    let u := slot K i (shortest (queues i s)) s
    have hu : u.queued = s.queued ∧ u.dropped = s.dropped ∧ u.failed = s.failed + s.queued := by
      cases i <;> simp [u, slot, forward, retry, shortest, queues] at h ⊢ <;> simp [h]
    have r := ih u (hu.1.trans h)
    change (run K i u (route K i u n)).queued = _ ∧
      (run K i u (route K i u n)).dropped = _ ∧ (run K i u (route K i u n)).failed = _
    rw [r.1, r.2.1, r.2.2, hu.1, hu.2.1, hu.2.2, Nat.succ_mul]
    omega

/-- At most one packet remains at burst end. Only the A-blocked world retries. -/
theorem fresh_burst (K n : Nat) (hK : 0 < K) (i : Side) :
    let s := run K i empty (fresh K n i)
    s.queued ≤ 1 ∧ s.dropped = 0 ∧ s.failed = if i = A then n else 0 := by
  cases n with
  | zero => simp [fresh, route, run, empty]
  | succ n =>
    let u := slot K i A empty
    have hu : u.queued = (if i = A then 1 else 0) ∧ u.dropped = 0 ∧ u.failed = u.queued := by
      cases i <;> simp [u, slot, forward, retry, empty, hK]
    have r := steady K i u n hu.1
    have first : shortest (queues i empty) = A := by simp [shortest, queues, empty]
    simp only [fresh, route, first, run]
    change (run K i u (route K i u n)).queued ≤ 1 ∧
      (run K i u (route K i u n)).dropped = 0 ∧
      (run K i u (route K i u n)).failed = if i = A then n + 1 else 0
    rw [r.1, r.2.1, r.2.2, hu.2.1, hu.2.2, hu.1]
    cases i <;> simp [Nat.add_comm]

theorem fresh_counts (K n : Nat) (hK : 0 < K) (i : Side) :
    let s := finish K i (fresh K n i)
    s.dropped = 0 ∧ s.delivered = n ∧ s.failed = (if i = A then n else 0) ∧
    s.attempts = 2 * n + s.failed := by
  have r := fresh_burst K n hK i
  have h := finish_counts K i (fresh K n i)
  have q := run_queue K i empty (fresh K n i) (by simp [empty])
  have hl : (fresh K n i).length = n := route_length K i empty n
  simp only [empty, Nat.zero_add] at *
  omega

/-! ## A stale trace cannot adapt its first choice or later retries. -/

private theorem retry_tail (K : Nat) (i : Side) (s : State) (cs : List Side)
    (h : 0 < s.queued) :
    (run K i s cs).failed = s.failed + cs.length := by
  induction cs generalizing s with
  | nil => simp [run]
  | cons c cs ih =>
    have hs : 0 < (slot K i c s).queued ∧ (slot K i c s).failed = s.failed + 1 := by
      unfold slot forward
      split <;> (try split) <;> simp [retry, Nat.ne_of_gt h, h]
    rw [run, ih _ hs.1, hs.2, List.length_cons]
    omega

/-- If the first chosen relay is blocked, it attempts in every burst slot. -/
theorem first_blocked (K : Nat) (hK : 0 < K) (i : Side) (cs : List Side) :
    (finish K i (i :: cs)).failed = (i :: cs).length := by
  have h := finish_counts K i (i :: cs)
  rw [h.2.2.2.2.2, run, retry_tail _ _ _ _ (by simp [slot, forward, retry, empty, hK])]
  simp [slot, forward, retry, empty, hK, Nat.add_comm]

theorem count_both (cs : List Side) : cs.count A + cs.count B = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [List.count_cons] <;> omega

/-- An unnormalised mean of a statistic over the two possible blocked relays. -/
def total (K a b : Nat) (tr : Trace) (f : State → Nat) : Nat :=
  a * f (finish K A (tr A)) + b * f (finish K B (tr B))

theorem fresh_totals (K n a b : Nat) (hK : 0 < K) :
    total K a b (fresh K n) State.dropped = 0 ∧
    total K a b (fresh K n) State.delivered = (a+b) * n ∧
    total K a b (fresh K n) State.failed = a * n ∧
    total K a b (fresh K n) State.attempts = (2*(a+b)+a) * n := by
  obtain ⟨dA,yA,fA,tA⟩ := fresh_counts K n hK A
  obtain ⟨dB,yB,fB,tB⟩ := fresh_counts K n hK B
  simp [total, dA, yA, fA, tA, dB, yB, fB, tB, Nat.add_mul, Nat.mul_add, Nat.mul_left_comm a 2,
        Nat.mul_left_comm b 2, Nat.mul_assoc]
  omega

theorem stale_failures (K a b : Nat) (hK : 0 < K) (hab : a ≤ b) (cs : List Side) :
    a * cs.length ≤ total K a b (stale cs) State.failed := by
  cases cs with
  | nil => simp
  | cons c cs =>
    cases c with
    | A =>
      unfold total stale
      rw [first_blocked K hK]
      omega
    | B =>
      unfold total stale
      rw [first_blocked K hK]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hab) (Nat.le_add_left _ _)

/-- Exact stale loss and the two lower bounds, with x = count A. -/
theorem stale_losses (K a b : Nat) (hab : a ≤ b) (cs : List Side) :
    let x := cs.count A
    let n := cs.length
    let d := total K a b (stale cs) State.dropped
    d = a * (x - K) + b * (n - x - K) ∧
    a * ((x - K) + (n - x - K)) ≤ d ∧
    a * (n - 2*K) ≤ a * ((x - K) + (n - x - K)) := by
  have hc := count_both cs
  have hB : cs.count B = cs.length - cs.count A := by omega
  have dA := (finish_counts K A cs).2.2.1
  have dB := (finish_counts K B cs).2.2.1
  simp only [total, stale, dA, dB, hB]
  refine ⟨trivial, ?_, Nat.mul_le_mul_left _ (by omega)⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _

/-- Fill B up to capacity and send all surplus to A. -/
def splitPlan (K n : Nat) : List Side :=
  List.replicate (n - K) A ++ List.replicate (min n K) B

theorem sharp_losses (K n a b : Nat) :
    (splitPlan K n).length = n ∧
    total K a b (stale (splitPlan K n)) State.dropped = a * (n - 2*K) := by
  have dA := (finish_counts K A (splitPlan K n)).2.2.1
  have dB := (finish_counts K B (splitPlan K n)).2.2.1
  simp only [total, stale, dA, dB]
  simp [splitPlan, List.count_replicate]
  have hx : n - K - K = n - 2 * K := by omega
  have hy : min n K - K = 0 := by omega
  simp [hx, hy]

/-! ## Pooled attempts per delivery

The numerator and denominator are aggregated separately. No per-world ratio
is averaged, and no natural-number division is used.
-/

private theorem world_balance (K : Nat) (i : Side) (cs : List Side) :
    let s := finish K i cs
    s.delivered + s.dropped = cs.length ∧
    s.attempts = cs.length + s.delivered + s.failed := by
  have h := finish_counts K i cs
  have hc : cs.count i ≤ cs.length := List.count_le_length
  omega

theorem stale_balance (K a b : Nat) (cs : List Side) :
    let t := total K a b (stale cs)
    t State.delivered + t State.dropped = (a+b) * cs.length ∧
    t State.attempts = (a+b) * cs.length + t State.delivered + t State.failed := by
  have u := world_balance K A cs
  have v := world_balance K B cs
  have yA := congrArg (a * ·) u.1
  have yB := congrArg (b * ·) v.1
  simp only [total, stale, u.2, v.2, Nat.add_mul, Nat.mul_add] at yA yB ⊢
  omega

theorem stale_delivered_pos (K a b : Nat) (hK : 0 < K) (hw : 0 < a+b)
    (cs : List Side) (hn : 0 < cs.length) :
    0 < total K a b (stale cs) State.delivered := by
  have pos (i : Side) : 0 < (finish K i cs).delivered := by
    have h := finish_counts K i cs
    have hc : cs.count i ≤ cs.length := List.count_le_length
    omega
  unfold total stale
  by_cases ha : 0 < a
  · exact Nat.lt_of_lt_of_le (Nat.mul_pos ha (pos A)) (Nat.le_add_right _ _)
  · have hb : 0 < b := by omega
    exact Nat.lt_of_lt_of_le (Nat.mul_pos hb (pos B)) (Nat.le_add_left _ _)

theorem stale_bounds (K a b : Nat) (hK : 0 < K) (hab : a ≤ b) (cs : List Side) :
    let n := cs.length
    let y := total K a b (stale cs) State.delivered
    let t := total K a b (stale cs) State.attempts
    y ≤ (a+b)*n - a*(n-2*K) ∧ y + (a+b+a)*n ≤ t := by
  have h := stale_balance K a b cs
  have d := stale_losses K a b hab cs
  have f := stale_failures K a b hK hab cs
  have e : (a+b+a) * cs.length = (a+b) * cs.length + a * cs.length := Nat.add_mul _ _ _
  omega

private theorem ratio_le {Y T D L : Nat} (hy : Y ≤ D) (ht : Y + L ≤ T) :
    (D+L)*Y ≤ D*T := by
  calc
    (D+L)*Y = D*Y + Y*L := by rw [Nat.add_mul, Nat.mul_comm L Y]
    _ ≤ D*Y + D*L := Nat.add_le_add_left (Nat.mul_le_mul_right _ hy) _
    _ = D*(Y+L) := (Nat.mul_add _ _ _).symm
    _ ≤ D*T := Nat.mul_le_mul_left _ ht

/-- With p = a/(a+b), fresh pooled attempts per delivery equal 2+p. -/
theorem fresh_ratio (K n a b : Nat) (hK : 0 < K) (hn : 0 < n) (hw : 0 < a+b) :
    let y := total K a b (fresh K n) State.delivered
    let t := total K a b (fresh K n) State.attempts
    0 < y ∧ (2*(a+b)+a)*y = (a+b)*t := by
  have h := fresh_totals K n a b hK
  dsimp only
  rw [h.2.1, h.2.2.2]
  exact ⟨Nat.mul_pos hw hn, Nat.mul_left_comm _ _ _⟩

/-- Stale pooled attempts per delivery are at least
1 + n(1+p)/(n - p·max(n-2K,0)). Both denominators are positive. -/
theorem stale_ratio (K a b : Nat) (hK : 0 < K) (hab : a ≤ b) (hw : 0 < a+b)
    (cs : List Side) (hn : 0 < cs.length) :
    let n := cs.length
    let y := total K a b (stale cs) State.delivered
    let t := total K a b (stale cs) State.attempts
    let d := (a+b)*n - a*(n-2*K)
    0 < y ∧ 0 < d ∧ (d + (a+b+a)*n)*y ≤ d*t := by
  have h := stale_bounds K a b hK hab cs
  have pos := stale_delivered_pos K a b hK hw cs hn
  exact ⟨pos, Nat.lt_of_lt_of_le pos h.1, ratio_le h.1 h.2⟩

/-- Direct comparison of pooled ratios on a common burst length. -/
theorem fresh_le_stale (K a b : Nat) (hK : 0 < K) (hab : a ≤ b) (cs : List Side) :
    let f := total K a b (fresh K cs.length)
    let s := total K a b (stale cs)
    f State.attempts * s State.delivered ≤ f State.delivered * s State.attempts := by
  have h := stale_bounds K a b hK hab cs
  have hf := fresh_totals K cs.length a b hK
  dsimp only
  rw [hf.2.1, hf.2.2.2, show 2*(a+b)+a = (a+b)+(a+b+a) by omega, Nat.add_mul]
  exact ratio_le (Nat.le_trans h.1 (Nat.sub_le _ _)) h.2

/-! ## Conditional randomisation

A lottery chooses an entire stale routing sequence with a natural weight.
The same lottery applies in both hidden states. This permits arbitrary
dependence between decisions at different slots. After clearing denominators
it represents any finite rational distribution on sequences of length n.
-/

abbrev Lottery (n : Nat) := List (Nat × {cs : List Side // cs.length = n})

def mass {n : Nat} : Lottery n → Nat
  | [] => 0
  | (r, _) :: xs => r + mass xs

def lotteryTotal {n : Nat} (K a b : Nat) : Lottery n → (State → Nat) → Nat
  | [], _ => 0
  | (r, cs) :: xs, f => r * total K a b (stale cs.val) f + lotteryTotal K a b xs f

/-- Lift a linear inequality through the independent choice of a plan. -/
private theorem lift_bound {n : Nat} (K a b : Nat) (xs : Lottery n)
    (k x y : Nat) (f g : State → Nat)
    (h : ∀ cs : List Side, cs.length = n →
      k + x * total K a b (stale cs) f ≤ y * total K a b (stale cs) g) :
    mass xs * k + x * lotteryTotal K a b xs f ≤ y * lotteryTotal K a b xs g := by
  induction xs with
  | nil => simp [mass, lotteryTotal]
  | cons p xs ih =>
    obtain ⟨r,cs,hcs⟩ := p
    have pt := Nat.mul_le_mul_left r (h cs hcs)
    simp only [mass, lotteryTotal, Nat.add_mul, Nat.mul_add, Nat.mul_left_comm x r,
      Nat.mul_left_comm y r] at pt ⊢
    omega

private theorem lift_floor {n : Nat} (K a b : Nat) (xs : Lottery n) (k : Nat)
    (f : State → Nat) (h : ∀ cs : List Side, cs.length = n → k ≤ total K a b (stale cs) f) :
    mass xs * k ≤ lotteryTotal K a b xs f := by
  simpa using lift_bound K a b xs k 0 1 f f (by simpa using h)

theorem lottery_bounds {n : Nat} (K a b : Nat) (hK : 0 < K) (hab : a ≤ b) (xs : Lottery n) :
    mass xs * (a * (n-2*K)) ≤ lotteryTotal K a b xs State.dropped ∧
    mass xs * (a * n) ≤ lotteryTotal K a b xs State.failed := by
  constructor
  · apply lift_floor
    intro cs hcs
    subst n
    have h := stale_losses K a b hab cs
    exact Nat.le_trans h.2.2 h.2.1
  · apply lift_floor
    intro cs hcs
    subst n
    exact stale_failures K a b hK hab cs

theorem lottery_ratio {n : Nat} (K a b : Nat) (hK : 0 < K) (hab : a ≤ b) (hw : 0 < a+b)
    (xs : Lottery n) (hm : 0 < mass xs) (hn : 0 < n) :
    let y := lotteryTotal K a b xs State.delivered
    let t := lotteryTotal K a b xs State.attempts
    let d := (a+b)*n - a*(n-2*K)
    0 < y ∧ 0 < d ∧ (d + (a+b+a)*n)*y ≤ d*t := by
  let d := (a+b)*n - a*(n-2*K)
  have pos := lift_floor K a b xs 1 State.delivered (by
    intro cs hcs
    exact stale_delivered_pos K a b hK hw cs (by omega))
  have hd : 0 < d := by
    have h := stale_ratio K a b hK hab hw (splitPlan K n) (by rw [(sharp_losses K n a b).1]; exact hn)
    simpa only [(sharp_losses K n a b).1] using h.2.1
  have h := lift_bound K a b xs 0 (d + (a+b+a)*n) d State.delivered State.attempts (by
    intro cs hcs
    have r := stale_ratio K a b hK hab hw cs (by omega)
    simpa only [Nat.zero_add, hcs] using r.2.2)
  exact ⟨by omega, hd, by simpa using h⟩

/-! ## A sharper joint bound

The first relay selected incurs n retries if blocked. In the other world,
every packet sent to the other relay costs at least one failed attempt. The
sum of losses and retries therefore has a threshold at K, earlier than the
loss threshold at 2K.
-/

private theorem retries_cover_arrivals (K : Nat) (hK : 0 < K) (i : Side)
    (s : State) (cs : List Side) :
    s.failed + cs.count i ≤ (run K i s cs).failed := by
  induction cs generalizing s with
  | nil => simp [run]
  | cons c cs ih =>
    have hs : s.failed + (if c = i then 1 else 0) ≤ (slot K i c s).failed := by
      unfold slot forward
      split <;> (try split) <;> simp only [retry] <;> split <;> simp_all <;> omega
    rw [run, List.count_cons]
    simp only [beq_iff_eq]
    have h := ih (slot K i c s)
    omega

theorem joint_cost (K a b : Nat) (hK : 0 < K) (hab : a ≤ b) (cs : List Side) :
    let s := total K a b (stale cs)
    a * (cs.length + (cs.length-K)) ≤ s State.dropped + s State.failed := by
  have hf (i : Side) : cs.count i ≤ (finish K i cs).failed := by
    rw [(finish_counts K i cs).2.2.2.2.2]
    simpa [empty] using retries_cover_arrivals K hK i empty cs
  have he : (finish K A cs).failed = cs.length ∨ (finish K B cs).failed = cs.length := by
    cases cs with
    | nil => exact Or.inl rfl
    | cons c cs =>
      cases c with
      | A => exact Or.inl (first_blocked K hK A cs)
      | B => exact Or.inr (first_blocked K hK B cs)
  have u : cs.length + (cs.length-K) ≤ (finish K A cs).dropped + (finish K B cs).dropped +
      (finish K A cs).failed + (finish K B cs).failed := by
    have hA := hf A
    have hB := hf B
    have dA := (finish_counts K A cs).2.2.1
    have dB := (finish_counts K B cs).2.2.1
    have hc := count_both cs
    omega
  have bd := Nat.mul_le_mul_right (finish K B cs).dropped hab
  have bf := Nat.mul_le_mul_right (finish K B cs).failed hab
  apply Nat.le_trans (Nat.mul_le_mul_left a u)
  simp only [Nat.mul_add, total, stale]
  omega

private theorem joint_attempts (K a b : Nat) (hK : 0 < K) (hab : a ≤ b) (cs : List Side) :
    let s := total K a b (stale cs)
    2 * s State.delivered + a * (cs.length + (cs.length-K)) ≤ s State.attempts := by
  have h := stale_balance K a b cs
  have j := joint_cost K a b hK hab cs
  omega

private theorem joint_cross {Y T D L : Nat} (hy : Y ≤ D) (ht : 2*Y + L ≤ T) :
    (2*D+L)*Y ≤ D*T := by
  calc
    (2*D+L)*Y = D*(2*Y) + Y*L := by rw [Nat.add_mul]; ac_rfl
    _ ≤ D*(2*Y) + D*L := Nat.add_le_add_left (Nat.mul_le_mul_right _ hy) _
    _ = D*(2*Y+L) := (Nat.mul_add _ _ _).symm
    _ ≤ D*T := Nat.mul_le_mul_left _ ht

/-- A stronger ratio lower bound of 2 + p·(n + (n-K)⁺)/(n - p·(n-2K)⁺). -/
theorem joint_ratio (K a b : Nat) (hK : 0 < K) (hab : a ≤ b) (cs : List Side) :
    let n := cs.length
    let s := total K a b (stale cs)
    let d := (a+b)*n - a*(n-2*K)
    (2*d + a*(n+(n-K))) * s State.delivered ≤ d * s State.attempts :=
  joint_cross (stale_bounds K a b hK hab cs).1 (joint_attempts K a b hK hab cs)

/-- Every stale plan is strictly worse already when n exceeds one queue. -/
theorem fresh_lt_stale_of_gt_capacity (K a b : Nat) (hK : 0 < K) (ha : 0 < a)
    (hab : a ≤ b) (cs : List Side) (hn : K < cs.length) :
    let f := total K a b (fresh K cs.length)
    let s := total K a b (stale cs)
    f State.attempts * s State.delivered < f State.delivered * s State.attempts := by
  have hf := fresh_totals K cs.length a b hK
  have pos := stale_delivered_pos K a b hK (by omega) cs (by omega)
  have hy := Nat.le_trans (stale_bounds K a b hK hab cs).1 (Nat.sub_le _ _)
  have h := joint_cross hy (joint_attempts K a b hK hab cs)
  have gap : a * cs.length < a * (cs.length + (cs.length-K)) :=
    Nat.mul_lt_mul_of_pos_left (by omega) ha
  dsimp only
  rw [hf.2.1, hf.2.2.2, Nat.add_mul, Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left gap _) pos) h

theorem lottery_joint_ratio {n : Nat} (K a b : Nat) (hK : 0 < K) (hab : a ≤ b)
    (xs : Lottery n) :
    let s := lotteryTotal K a b xs
    let d := (a+b)*n - a*(n-2*K)
    (2*d + a*(n+(n-K))) * s State.delivered ≤ d * s State.attempts := by
  let d := (a+b)*n - a*(n-2*K)
  have h := lift_bound K a b xs 0 (2*d + a*(n+(n-K))) d State.delivered State.attempts (by
    intro cs hcs
    simpa only [Nat.zero_add, hcs] using joint_ratio K a b hK hab cs)
  simpa using h

theorem fresh_lt_lottery_of_gt_capacity {n : Nat} (K a b : Nat) (hK : 0 < K)
    (ha : 0 < a) (hab : a ≤ b) (xs : Lottery n) (hm : 0 < mass xs) (hn : K < n) :
    let f := total K a b (fresh K n)
    let s := lotteryTotal K a b xs
    f State.attempts * s State.delivered < f State.delivered * s State.attempts := by
  let f := total K a b (fresh K n)
  have h := lift_bound K a b xs 1 (f State.attempts) (f State.delivered)
      State.delivered State.attempts (by
    intro cs hcs
    have r := fresh_lt_stale_of_gt_capacity K a b hK ha hab cs (by omega)
    rw [Nat.add_comm]
    simpa only [hcs] using r)
  dsimp only [f] at h
  omega

/-- For positive minority weight and n > 2K, the pooled ratio gap is strict. -/
theorem fresh_lt_stale (K a b : Nat) (hK : 0 < K) (ha : 0 < a) (hab : a ≤ b)
    (cs : List Side) (hn : 2*K < cs.length) :
    let f := total K a b (fresh K cs.length)
    let s := total K a b (stale cs)
    f State.attempts * s State.delivered < f State.delivered * s State.attempts :=
  fresh_lt_stale_of_gt_capacity K a b hK ha hab cs (by omega)

theorem fresh_lt_lottery {n : Nat} (K a b : Nat) (hK : 0 < K) (ha : 0 < a) (hab : a ≤ b)
    (xs : Lottery n) (hm : 0 < mass xs) (hn : 2*K < n) :
    let f := total K a b (fresh K n)
    let s := lotteryTotal K a b xs
    f State.attempts * s State.delivered < f State.delivered * s State.attempts :=
  fresh_lt_lottery_of_gt_capacity K a b hK ha hab xs hm (by omega)

/-! ## Attainment

When both hidden states are equally likely, first send to A and place the
last min(K, n-K) packets at B. This plan attains both the loss floor and the
joint ratio bound. For n ≤ K it always chooses A and matches fresh at any
prior.
-/

def fairPlan (K n : Nat) : List Side :=
  let y := min K (n - K)
  List.replicate (n - y) A ++ List.replicate y B

private theorem run_two_blocks (K : Nat) (hK : 0 < K) (i j : Side) (hij : i ≠ j)
    (s : State) (hs : s.queued = 0) (x y : Nat) :
    (run K i s (List.replicate x j ++ List.replicate y i)).failed = s.failed + y := by
  induction x generalizing s with
  | zero =>
    cases y with
    | zero => rfl
    | succ y =>
      rw [List.replicate_zero, List.nil_append, List.replicate_succ, run]
      rw [retry_tail _ _ _ _ (by simp [slot, forward, retry, hs, hK])]
      simp [slot, forward, retry, hs, hK]
      omega
  | succ x ih =>
    rw [List.replicate_succ, List.cons_append, run]
    rw [ih _ (by simp [slot, forward, retry, Ne.symm hij, hs])]
    simp [slot, forward, retry, Ne.symm hij, hs]

theorem fair_counts (K n a b : Nat) (hK : 0 < K) :
    let cs := fairPlan K n
    let s := total K a b (stale cs)
    cs.length = n ∧ s State.dropped = a*(n-2*K) ∧ s State.failed = a*n + b*min K (n-K) := by
  let y := min K (n-K)
  have hl : (fairPlan K n).length = n := by simp [fairPlan]; omega
  have dA : (finish K A (fairPlan K n)).dropped = n-2*K := by
    rw [(finish_counts K A (fairPlan K n)).2.2.1]
    simp [fairPlan, List.count_replicate]
    omega
  have dB : (finish K B (fairPlan K n)).dropped = 0 := by
    rw [(finish_counts K B (fairPlan K n)).2.2.1]
    simp [fairPlan, List.count_replicate]
    omega
  have fA : (finish K A (fairPlan K n)).failed = n := by
    by_cases hn : n = 0
    · subst n
      simp [fairPlan, finish, run, empty, recover]
    · have hx : n-y = n-y-1+1 := by unfold y; omega
      have hr : fairPlan K n = A :: (List.replicate (n-y-1) A ++ List.replicate y B) := by
        change List.replicate (n-y) A ++ List.replicate y B = _
        conv => lhs; rw [hx, List.replicate_succ, List.cons_append]
      rw [hr, first_blocked K hK, ← hr, hl]
  have fB : (finish K B (fairPlan K n)).failed = y := by
    rw [(finish_counts K B (fairPlan K n)).2.2.2.2.2]
    exact (run_two_blocks K hK B A (by decide) empty rfl (n-y) y).trans (Nat.zero_add _)
  simp [total, stale, hl, dA, dB, fA, fB, y]

/-- Exact equality in the joint ratio bound at a symmetric prior. -/
theorem sharp_fair_ratio (K n a : Nat) (hK : 0 < K) :
    let s := total K a a (stale (fairPlan K n))
    let d := (a+a)*n - a*(n-2*K)
    s State.delivered = d ∧ s State.attempts = 2*d + a*(n+(n-K)) := by
  have h := stale_balance K a a (fairPlan K n)
  obtain ⟨hl,hd,hf⟩ := fair_counts K n a a hK
  rw [hl] at h
  have hsum : a*(n+(n-K)) = a*n + a*min K (n-K) + a*(n-2*K) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    congr 1
    omega
  omega

/-- No universal strict improvement is possible for n ≤ K. -/
theorem matches_fresh (K n a b : Nat) (hK : 0 < K) (hn : n ≤ K) :
    let s := total K a b (stale (fairPlan K n))
    let f := total K a b (fresh K n)
    s State.dropped = f State.dropped ∧ s State.failed = f State.failed ∧
    s State.delivered = f State.delivered ∧ s State.attempts = f State.attempts := by
  obtain ⟨hl,hd,hf⟩ := fair_counts K n a b hK
  have h := stale_balance K a b (fairPlan K n)
  rw [hl] at h
  have u := fresh_totals K n a b hK
  have hx : (2*(a+b)+a)*n = 2*((a+b)*n)+a*n := by rw [Nat.add_mul, Nat.mul_assoc]
  simp only [Nat.sub_eq_zero_of_le hn, Nat.sub_eq_zero_of_le (show n ≤ 2*K by omega),
    Nat.min_zero, Nat.mul_zero, Nat.add_zero] at hd hf
  omega

end Relay

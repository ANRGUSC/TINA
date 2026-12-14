import Std

/-!
# Waiting with distributed storage on a single two-hop route

A unit is offered to the source in each slot of a final-hop outage. The
first hop always succeeds at the MAC layer, even if the receiving queue
drops the packet. A nonempty relay can then pay for one unsuccessful attempt.
The tree always tries. Pressure may skip according to any realized retry mask.

On recovery, reliable draining releases the pressure gate. First empty the
relay, then move each remaining source packet all the way to the sink. This
uses one relay place and no simultaneous transmissions during the drain.
-/

namespace Tandem

inductive Policy where
  | tree
  | pressure
  deriving DecidableEq, Repr

structure State where
  source : Nat
  relay : Nat
  sourceDrops : Nat
  relayDrops : Nat
  first : Nat
  failed : Nat
  deriving DecidableEq, Repr

def threshold (p : Policy) (H q : Nat) : Nat :=
  match p with
  | .tree => 0
  | .pressure => q + H

/-- Admit before testing the first hop. A MAC success removes the packet
from the source even when the relay rejects it. -/
def ingress (S K H : Nat) (p : Policy) (x : State) : State :=
  let q := min S (x.source + 1)
  let f := if threshold p H x.relay < q then 1 else 0
  { source := q - f
    relay := min K (x.relay + f)
    sourceDrops := x.sourceDrops + (x.source + 1 - S)
    relayDrops := x.relayDrops + (x.relay + f - K)
    first := x.first + f
    failed := x.failed }

def step (S K H : Nat) (p : Policy) (retry : Bool) (x : State) : State :=
  let y := ingress S K H p x
  { y with failed :=
      x.failed + if 0 < y.relay ∧ (p = .tree ∨ retry = true) then 1 else 0 }

def runWith (S K H : Nat) (p : Policy) (retry : Nat → Bool) : Nat → State
  | 0 => ⟨0, 0, 0, 0, 0, 0⟩
  | t + 1 => step S K H p (retry t) (runWith S K H p retry t)

/-- With a matched source the pressure gate can use both physical buffers. -/
def run (K H : Nat) := runWith (K + H) K H

structure Score where
  delivered : Nat
  drops : Nat
  attempts : Nat
  deriving Repr, DecidableEq

/-- Count all attempts, including those made before recovery. -/
def drain (x : State) : Score :=
  { delivered := x.source + x.relay
    drops := x.sourceDrops + x.relayDrops
    attempts := x.first + x.failed + 2 * x.source + x.relay }

/-- The pressure gate can reach at most this much of the relay buffer. -/
def usable (S K H : Nat) : Nat := min K (S - H)

/-- Effective combined storage. Source space above K+H cannot be retained
because the first hop keeps sending even into a full relay. -/
def effective (S K H : Nat) : Nat := min S (K + H) + usable S K H

variable {S K H n : Nat} {x : State}

structure Shape (S K H : Nat) (x : State) : Prop where
  sourceCap : x.source ≤ S
  relayCap : x.relay ≤ K
  upper : x.source ≤ x.relay + H
  lower : x.relay = 0 ∨ x.relay + H ≤ x.source + 1
  reachable : x.relay ≤ S - H

theorem shape_step (hx : Shape S K H x) (b : Bool) :
    Shape S K H (step S K H .pressure b x) := by
  rcases hx with ⟨hs, hr, hu, hl, he⟩
  constructor <;> simp only [step, ingress, threshold] <;> split <;> omega

theorem shape (S K H : Nat) (retry : Nat → Bool) (n : Nat) :
    Shape S K H (runWith S K H .pressure retry n) := by
  induction n with
  | zero => constructor <;> simp [runWith]
  | succ t ih => exact shape_step ih (retry t)

theorem Shape.bound (hx : Shape S K H x) :
    x.source + x.relay ≤ effective S K H := by
  rcases hx with ⟨hs, hr, hu, hl, he⟩
  unfold effective usable
  omega

theorem occupancy_step (hx : Shape S K H x) (b : Bool) :
    (step S K H .pressure b x).source + (step S K H .pressure b x).relay =
      min (x.source + x.relay + 1) (effective S K H) := by
  rcases hx with ⟨hs, hr, hu, hl, he⟩
  simp only [step, ingress, threshold, effective, usable]
  split <;> omega

theorem occupancy (S K H : Nat) (retry : Nat → Bool) (n : Nat) :
    (runWith S K H .pressure retry n).source +
      (runWith S K H .pressure retry n).relay = min n (effective S K H) := by
  induction n with
  | zero => simp [runWith]
  | succ t ih =>
    rw [runWith, occupancy_step (shape S K H retry t), ih]
    omega

/-- Each offered packet is in exactly one of the two queues or loss counters.
The first-hop counter also includes acknowledged relay overflow. -/
theorem accounting (S K H : Nat) (p : Policy) (retry : Nat → Bool) (n : Nat) :
    let x := runWith S K H p retry n
    x.source + x.relay + (x.sourceDrops + x.relayDrops) = n ∧
    x.first = x.relay + x.relayDrops := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    dsimp only at ih
    simp only [runWith, step, ingress]
    split <;> omega

theorem pressure_drops (S K H : Nat) (retry : Nat → Bool) (n : Nat) :
    (drain (runWith S K H .pressure retry n)).drops = n - effective S K H := by
  have h := (accounting S K H .pressure retry n).1
  have hm := occupancy S K H retry n
  simp only [drain]
  omega

theorem no_relay_drop (h : S ≤ K + H) (retry : Nat → Bool) (n : Nat) :
    (runWith S K H .pressure retry n).relayDrops = 0 := by
  induction n with
  | zero => rfl
  | succ t ih =>
    have hr := (shape S K H retry t).relayCap
    simp only [runWith, step, ingress, threshold]
    split <;> omega

theorem no_source_drop (h : K + H < S) (retry : Nat → Bool) (n : Nat) :
    (runWith S K H .pressure retry n).sourceDrops = 0 := by
  induction n with
  | zero => rfl
  | succ t ih =>
    have hr := (shape S K H retry t).relayCap
    have hu := (shape S K H retry t).upper
    simp only [runWith, step, ingress]
    omega

/-- Matching the pressure threshold is necessary and sufficient to exploit
the entire combined storage, provided the relay has at least one place. -/
theorem effective_full_iff (S K H : Nat) (hK : 0 < K) :
    effective S K H = S + K ↔ S = K + H := by
  unfold effective usable
  omega

theorem relay_busy_iff (S K H : Nat) (retry : Nat → Bool) (n : Nat) :
    0 < (runWith S K H .pressure retry n).relay ↔
      H < n ∧ H < S ∧ 0 < K := by
  have hm := occupancy S K H retry n
  unfold effective usable at hm
  rcases shape S K H retry n with ⟨hs, hr, hu, hl, he⟩
  omega

/-- The number of paid final-hop failures. Slot t is indexed from zero. -/
def failures (S K H : Nat) (retry : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => failures S K H retry t +
      if (H < t + 1 ∧ H < S ∧ 0 < K) ∧ retry t = true then 1 else 0

theorem pressure_failures (S K H : Nat) (retry : Nat → Bool) (n : Nat) :
    (runWith S K H .pressure retry n).failed = failures S K H retry n := by
  induction n with
  | zero => rfl
  | succ t ih =>
    have hb := relay_busy_iff S K H retry (t + 1)
    simp only [runWith, step] at hb
    simp [runWith, step, hb, ih, failures]

theorem failures_le (S K H : Nat) (retry : Nat → Bool) (n : Nat) :
    failures S K H retry n ≤ n - H := by
  induction n with
  | zero => simp [failures]
  | succ t ih =>
    rw [failures]
    split <;> omega

theorem failures_always (hS : H < S) (hK : 0 < K) (n : Nat) :
    failures S K H (fun _ => true) n = n - H := by
  induction n with
  | zero => simp [failures]
  | succ t ih =>
    simp [failures, ih, hS, hK]
    split <;> omega

/-- The exact pressure score includes one extra paid first hop per packet
lost at the relay. Source overflow incurs no attempt. -/
theorem pressure_score (S K H : Nat) (retry : Nat → Bool) (n : Nat) :
    let m := effective S K H
    drain (runWith S K H .pressure retry n) =
      ⟨min n m, n - m, 2 * min n m + failures S K H retry n +
        (if K + H < S then n - m else 0)⟩ := by
  have ha := (accounting S K H .pressure retry n).2
  have hm := occupancy S K H retry n
  have hd := pressure_drops S K H retry n
  have hf := pressure_failures S K H retry n
  simp only [drain] at hd
  simp only [drain, Score.mk.injEq]
  split
  · rename_i h
    have hs := no_source_drop h retry n
    omega
  · rename_i h
    have hr := no_relay_drop (Nat.le_of_not_lt h) retry n
    omega

theorem tree_state (hS : 0 < S) (hK : 0 < K) (H : Nat) (retry : Nat → Bool) (n : Nat) :
    runWith S K H .tree retry n = ⟨0, min n K, 0, n - K, n, n⟩ := by
  induction n with
  | zero => simp [runWith]
  | succ t ih =>
    simp only [runWith, ih, step, ingress, threshold, State.mk.injEq, true_or, and_true]
    split <;> split <;> omega

theorem tree_score (hS : 0 < S) (hK : 0 < K) (H : Nat) (retry : Nat → Bool) (n : Nat) :
    drain (runWith S K H .tree retry n) = ⟨min n K, n - K, 2 * n + min n K⟩ := by
  rw [tree_state hS hK]
  simp only [drain, Score.mk.injEq]
  omega

/-- The universal storage lower bound for any loss accounting with no
departures during the outage, regardless of how the first hop was chosen. -/
theorem storage_bound (hs : x.source ≤ S) (hr : x.relay ≤ K)
    (ha : x.source + x.relay + (x.sourceDrops + x.relayDrops) = n) :
    n - (S + K) ≤ (drain x).drops := by
  simp only [drain]
  omega

theorem drops_lt_iff (hS : 0 < S) (hK : 0 < K) (H : Nat)
    (retry : Nat → Bool) (n : Nat) :
    (drain (runWith S K H .pressure retry n)).drops <
      (drain (runWith S K H .tree retry n)).drops ↔
      K < n ∧ K < effective S K H := by
  rw [pressure_drops, tree_score hS hK]
  dsimp only
  omega

/-- Strictly fewer attempts per delivery, with both denominators positive. -/
def Cheaper (a b : Score) : Prop :=
  0 < a.delivered ∧ 0 < b.delivered ∧
  a.attempts * b.delivered < b.attempts * a.delivered

/-- When n > K and retention is m > K, a budget of m + 2n already gives
a strict rate gain. At m = K we need a strict budget inequality instead. -/
private theorem rate_bound {m a : Nat} (hK : 0 < K) (hn : K < n)
    (hm : K ≤ m) (ha : a ≤ m + 2 * n) (hs : K = m → a < m + 2 * n) :
    a * K < (2 * n + K) * m := by
  rw [Nat.add_mul, Nat.mul_comm K m]
  rcases Nat.eq_or_lt_of_le hm with h | h
  · have hh := Nat.mul_lt_mul_of_pos_right (hs h) hK
    rw [Nat.add_mul] at hh
    subst m
    omega
  · have hh := Nat.mul_le_mul_right K ha
    rw [Nat.add_mul] at hh
    have ht := Nat.mul_lt_mul_of_pos_left h (show 0 < 2 * n by omega)
    omega

/-- If pressure can retain at least K packets, the exact criterion is
overflow of the tree or at least one fewer paid final-hop failure. -/
theorem cheaper_iff (hK : 0 < K) (hm : K ≤ effective S K H)
    (retry : Nat → Bool) (n : Nat) :
    Cheaper (drain (runWith S K H .pressure retry n))
      (drain (runWith S K H .tree retry n)) ↔
      K < n ∨ failures S K H retry n < n := by
  have hS : 0 < S := by unfold effective usable at hm; omega
  have hf := failures_le S K H retry n
  rw [pressure_score, tree_score hS hK]
  simp only [Cheaper]
  by_cases h : K < n
  · rw [Nat.min_eq_right (Nat.le_of_lt h)]
    refine iff_of_true ⟨by omega, hK, ?_⟩ (Or.inl h)
    apply rate_bound hK h (by omega)
    · split <;> omega
    · intro he
      have hfit : S ≤ K + H := by unfold effective usable at he; omega
      split <;> omega
  · rw [Nat.min_eq_left (show n ≤ K by omega),
        Nat.min_eq_left (show n ≤ effective S K H by omega)]
    have hz : n - effective S K H = 0 := by omega
    simp only [hz, ite_self, Nat.add_zero]
    by_cases hn : n = 0
    · subst n
      simp
    · rw [Nat.mul_lt_mul_right (show 0 < n by omega)]
      omega

/-- In particular the gain need not rely on suppressing any relay attempts. -/
theorem cheaper_always_retry_iff (hK : 0 < K) (hm : K ≤ effective S K H) (n : Nat) :
    Cheaper (drain (runWith S K H .pressure (fun _ => true) n))
      (drain (runWith S K H .tree (fun _ => true) n)) ↔
      K < n ∨ (0 < H ∧ 0 < n) := by
  rw [cheaper_iff hK hm]
  by_cases h : H = 0
  · have hS : H < S := by unfold effective usable at hm; omega
    rw [failures_always hS hK]
    omega
  · have hf := failures_le S K H (fun _ => true) n
    omega

theorem matched_capacity (K H : Nat) :
    effective (K + H) K H = 2 * K + H := by
  unfold effective usable
  omega

theorem matched_optimal (K H : Nat) (retry : Nat → Bool) (n : Nat)
    (hs : x.source ≤ K + H) (hr : x.relay ≤ K)
    (ha : x.source + x.relay + (x.sourceDrops + x.relayDrops) = n) :
    (drain (run K H .pressure retry n)).drops ≤ (drain x).drops := by
  have hb := storage_bound hs hr ha
  unfold run
  rw [pressure_drops, matched_capacity]
  omega

/-- Matched storage. The two drops formulas hold at every horizon. As soon
as the tree overflows, pressure improves both drops and cost per delivery. -/
theorem matched (hK : 0 < K) (H : Nat) (retry : Nat → Bool) (n : Nat) :
    let a := drain (run K H .pressure retry n)
    let b := drain (run K H .tree retry n)
    a.drops = n - (2 * K + H) ∧ b.drops = n - K ∧
      (a.drops < b.drops ↔ K < n) ∧ (K < n → Cheaper a b) := by
  have hS : 0 < K + H := by omega
  have hm : K ≤ effective (K + H) K H := by rw [matched_capacity]; omega
  dsimp only [run]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pressure_drops, matched_capacity]
  · rw [tree_score hS hK]
  · rw [drops_lt_iff hS hK, matched_capacity]
    omega
  · intro hn
    exact (cheaper_iff hK hm retry n).2 (Or.inl hn)

/-- Equal eleven-place queues with penalty two leave two relay places
unusable, but still protect nine more packets than the tree can retain. -/
theorem eleven_two (retry : Nat → Bool) (n : Nat) :
    let a := drain (runWith 11 11 2 .pressure retry n)
    let b := drain (runWith 11 11 2 .tree retry n)
    a.drops = n - 20 ∧ b.drops = n - 11 ∧
      (a.drops < b.drops ↔ 11 < n) ∧ (Cheaper a b ↔ 0 < n) := by
  have hm : effective 11 11 2 = 20 := by decide
  have hK : 0 < 11 := by decide
  have hf := failures_le 11 11 2 retry n
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pressure_drops, hm]
  · rw [tree_score hK hK]
  · rw [drops_lt_iff hK hK, hm]
    omega
  · rw [cheaper_iff hK (by omega)]
    omega

/-- Exact relay occupancy, including the initial H slots with no first hop. -/
theorem relay_size (S K H : Nat) (retry : Nat → Bool) (n : Nat) :
    (runWith S K H .pressure retry n).relay =
      min (usable S K H) ((n - H + 1) / 2) := by
  have hm := occupancy S K H retry n
  rcases shape S K H retry n with ⟨hs, hr, hu, hl, he⟩
  unfold effective usable at hm
  unfold usable
  omega

/-- The gain saturates at exactly the extra usable storage. -/
theorem drops_saved (hK : 0 < K) (hm : K ≤ effective S K H)
    (retry : Nat → Bool) (n : Nat) :
    (drain (runWith S K H .tree retry n)).drops =
      (drain (runWith S K H .pressure retry n)).drops +
        min (n - K) (effective S K H - K) := by
  have hS : 0 < S := by unfold effective usable at hm; omega
  rw [tree_score hS hK, pressure_drops]
  dsimp only
  omega

/-! ### Recovery certificate -/

/-- `Flush K s r d a` describes a complete reliable recovery starting with
s source and r relay residents, delivering d packets in a attempts. Every
constructor prepends one legal hop to a continuation, except the empty case.
Forwarding requires a free relay place. No arrivals, losses or idle costs
are allowed during this phase. -/
inductive Flush (K : Nat) : Nat → Nat → Nat → Nat → Prop where
  | empty : Flush K 0 0 0 0
  | deliver {s r d a : Nat} (fit : r + 1 ≤ K) (next : Flush K s r d a) :
      Flush K s (r + 1) (d + 1) (a + 1)
  | forward {s r d a : Nat} (room : r < K) (next : Flush K s (r + 1) d a) :
      Flush K (s + 1) r d (a + 1)

/-- Any legal interleaving gives the same two counts. -/
theorem flush_counts {s r d a : Nat} (h : Flush K s r d a) :
    d = s + r ∧ a = 2 * s + r := by
  induction h <;> omega

/-- A witness schedule first serves every relay resident, then alternates
forwarding and serving the remaining source residents one by one. -/
theorem flush_exists (hK : 0 < K) (s r : Nat) (hr : r ≤ K) :
    Flush K s r (s + r) (2 * s + r) := by
  induction r with
  | zero =>
    induction s with
    | zero => exact .empty
    | succ s ih =>
      rw [show 2 * (s + 1) = 2 * s + 1 + 1 by omega]
      exact .forward hK (.deliver hK ih)
  | succ r ih => exact .deliver hr (ih (by omega))

/-- The score used in the comparison has a concrete legal recovery. -/
theorem drain_realizable (hK : 0 < K) (S H : Nat) (p : Policy)
    (retry : Nat → Bool) (n : Nat) :
    let y := runWith S K H p retry n
    ∃ a, Flush K y.source y.relay (drain y).delivered a ∧
      (drain y).attempts = y.first + y.failed + a := by
  have hr : (runWith S K H p retry n).relay ≤ K := by
    cases n with
    | zero => simp [runWith]
    | succ t =>
      simp only [runWith, step, ingress]
      exact Nat.min_le_left _ _
  refine ⟨_, flush_exists hK _ _ hr, ?_⟩
  simp only [drain]
  omega

end Tandem

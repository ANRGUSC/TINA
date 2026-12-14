import Std

/-!
One packet arrives before service in each scheduled slot. The buffer holds
`k + 1` packets, counting any packet in service. A full buffer rejects the new
arrival even when the slot will deliver a packet. Only after the whole schedule
do we drain the backlog, with one successful attempt per packet.
-/

namespace Routing

inductive Slot where
  | hit
  | fail
  | idle
  deriving DecidableEq, Repr

/-- Slots without a delivery, including slots with no attempt. -/
def misses : List Slot → Nat
  | [] => 0
  | .hit :: xs => misses xs
  | .fail :: xs => misses xs + 1
  | .idle :: xs => misses xs + 1

/-- Only unsuccessful attempts count as failures. -/
def failures : List Slot → Nat
  | [] => 0
  | .hit :: xs => failures xs
  | .fail :: xs => failures xs + 1
  | .idle :: xs => failures xs

theorem misses_append (xs ys : List Slot) :
    misses (xs ++ ys) = misses xs + misses ys := by
  induction xs with
  | nil => simp [misses]
  | cons x xs ih => cases x <;> simp [misses, ih, Nat.add_right_comm]

theorem failures_append (xs ys : List Slot) :
    failures (xs ++ ys) = failures xs + failures ys := by
  induction xs with
  | nil => simp [failures]
  | cons x xs ih => cases x <;> simp [failures, ih, Nat.add_right_comm]

theorem misses_le_length (xs : List Slot) : misses xs ≤ xs.length := by
  induction xs with
  | nil => simp [misses]
  | cons x xs ih => cases x <;> simp only [misses, List.length_cons] <;> omega

/-- The queue length and the three cumulative counters. -/
structure State where
  queued : Nat
  dropped : Nat
  sent : Nat
  tried : Nat
  deriving DecidableEq, Repr

def initial : State := ⟨0, 0, 0, 0⟩

def enqueue (k : Nat) (s : State) : State :=
  if s.queued < k + 1 then {s with queued := s.queued + 1}
  else {s with dropped := s.dropped + 1}

theorem enqueue_pos (k : Nat) (s : State) : 0 < (enqueue k s).queued := by
  unfold enqueue
  split <;> simp only <;> omega

/-- Admission guarantees a nonempty queue, so every scheduled attempt can run. -/
def step (k : Nat) (s : State) (x : Slot) : State :=
  let u := enqueue k s
  match x with
  | .hit => {u with queued := u.queued - 1, sent := u.sent + 1, tried := u.tried + 1}
  | .fail => {u with tried := u.tried + 1}
  | .idle => u

/-- Process a schedule from any state, keeping the backlog for the next block. -/
def run (k : Nat) (s : State) : List Slot → State
  | [] => s
  | x :: xs => run k (step k s x) xs

theorem run_append (k : Nat) (s : State) (xs ys : List Slot) :
    run k s (xs ++ ys) = run k (run k s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (step k s x)

theorem step_capacity (k : Nat) (s : State) (x : Slot) (h : s.queued ≤ k + 1) :
    (step k s x).queued ≤ k + 1 := by
  cases x <;> simp only [step, enqueue] <;> split <;> simp only <;> omega

theorem run_capacity (k : Nat) (s : State) (xs : List Slot) (h : s.queued ≤ k + 1) :
    (run k s xs).queued ≤ k + 1 := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih _ (step_capacity k s x h)

/-- Drain recursively with no arrivals, failures or idle slots. -/
private def drainLoop : Nat → Nat → Nat → Nat → State
  | 0, d, r, a => ⟨0, d, r, a⟩
  | q + 1, d, r, a => drainLoop q d (r + 1) (a + 1)

def drain (s : State) : State := drainLoop s.queued s.dropped s.sent s.tried

theorem drain_eq (s : State) :
    drain s = ⟨0, s.dropped, s.sent + s.queued, s.tried + s.queued⟩ := by
  rcases s with ⟨q, d, r, a⟩
  simp only [drain]
  induction q generalizing r a with
  | zero => rfl
  | succ q ih => simp [drainLoop, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def finish (k : Nat) (xs : List Slot) : State := drain (run k initial xs)

def drops (k : Nat) (xs : List Slot) : Nat := (finish k xs).dropped
def delivered (k : Nat) (xs : List Slot) : Nat := (finish k xs).sent
def attempts (k : Nat) (xs : List Slot) : Nat := (finish k xs).tried

/-- The final arrival sees the backlog accumulated in all earlier slots. -/
theorem run_drops_last (k : Nat) (s : State) (xs : List Slot) (x : Slot)
    (h : s.queued ≤ k + 1) :
    (run k s (xs ++ [x])).dropped = s.dropped + (s.queued + misses xs - k) := by
  induction xs generalizing s with
  | nil =>
    cases x <;> simp only [List.nil_append, run, step, enqueue, misses] <;>
      split <;> simp only <;> omega
  | cons y ys ih =>
    rw [List.cons_append, run, ih _ (step_capacity k s y h)]
    cases y <;> simp only [step, enqueue, misses] <;> split <;> simp only <;> omega

theorem drops_last (k : Nat) (xs : List Slot) (x : Slot) :
    drops k (xs ++ [x]) = misses xs - k := by
  simp only [drops, finish, drain_eq]
  rw [run_drops_last k initial xs x (by simp [initial])]
  simp [initial]

theorem step_conservation (k : Nat) (s : State) (x : Slot) :
    let u := step k s x
    u.queued + u.sent + u.dropped = s.queued + s.sent + s.dropped + 1 := by
  cases x <;> simp only [step, enqueue] <;> split <;> simp only <;> omega

theorem run_conservation (k : Nat) (s : State) (xs : List Slot) :
    let u := run k s xs
    u.queued + u.sent + u.dropped = s.queued + s.sent + s.dropped + xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have hs := step_conservation k s x
    have ht := ih (step k s x)
    simp only [run, List.length_cons]
    omega

theorem conservation (k : Nat) (xs : List Slot) :
    delivered k xs + drops k xs = xs.length := by
  have h := run_conservation k initial xs
  simp only [delivered, drops, finish, drain_eq]
  simp only [initial] at h ⊢
  omega

theorem step_accounting (k : Nat) (s : State) (x : Slot) :
    let u := step k s x
    u.tried + s.sent = s.tried + u.sent + failures [x] := by
  cases x <;> simp only [step, enqueue, failures] <;> split <;> simp only <;> omega

theorem run_accounting (k : Nat) (s : State) (xs : List Slot) :
    let u := run k s xs
    u.tried + s.sent = s.tried + u.sent + failures xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have hs := step_accounting k s x
    have ht := ih (step k s x)
    have hf := failures_append [x] xs
    rw [List.singleton_append] at hf
    simp only [run]
    omega

theorem accounting (k : Nat) (xs : List Slot) :
    attempts k xs = delivered k xs + failures xs := by
  have h := run_accounting k initial xs
  simp only [attempts, delivered, finish, drain_eq]
  simp only [initial] at h ⊢
  omega

/-- Even a schedule with no hits can retain the first bufferful for the drain. -/
theorem delivery_lower_bound (k : Nat) (xs : List Slot) :
    min (k + 1) xs.length ≤ delivered k xs := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, x, rfl⟩
  · simp
  · rw [List.concat_eq_append]
    have hc := conservation k (ys ++ [x])
    rw [drops_last] at hc
    have hm := misses_le_length ys
    simp only [List.length_append, List.length_singleton] at hc ⊢
    omega

theorem delivery_pos (k : Nat) (xs : List Slot) (h : 0 < xs.length) :
    0 < delivered k xs := by
  have hb := delivery_lower_bound k xs
  omega

end Routing

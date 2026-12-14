import Sea.Schedule
import Sea.Commitment

/-!
# From mixed report ages to packet drops and attempts

All entries in a schedule are evaluated on the same realization of the
channel. No multiplication of per-slot success probabilities is used.
The controller at each opportunity may optimize any objective using
everything available through its information cutoff.
-/
namespace Remote

open Forecast Routing Commitment

variable {s f H : Nat} {xs : List Use} {z : Use}

theorem lower (h : History) (hs : f ≤ s) (ok : Good H xs) (p : Policy) :
    floor s f H xs ≤ tree s f H h (fun w => misses (schedule H xs p w)) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have v := ok x (List.mem_cons_self ..)
    rw [floor_cons, risk_cons]
    exact Nat.add_le_add (horizon_floor s f H x.time x.age hs v.1 v.2 h (p x))
      (ih (fun a ha => ok a (List.mem_cons_of_mem x ha)))

theorem exact_misses (s f : Nat) (h : History) (ok : Good H xs) :
    tree s f H h (fun w => misses (schedule H xs holdLast w)) = floor s f H xs := by
  induction xs with
  | nil => exact (tree_const s f H h 0).trans (Nat.mul_zero _)
  | cons x xs ih =>
    have v := ok x (List.mem_cons_self ..)
    rw [floor_cons, risk_cons]
    rw [ih (fun a ha => ok a (List.mem_cons_of_mem x ha))]
    exact congrArg (fun n => n + floor s f H xs) (horizon_attain s f H x.time x.age v.1 v.2 h)

/-- A common normalizer converts the predictor to a total miss count
across the physical schedules. -/
theorem expected_misses (s f : Nat) (h : History) (ok : Good H xs) :
    total (worlds s f H h) (fun w => misses (schedule H xs holdLast w)) = floor s f H xs :=
  (worlds_tree ..).trans (exact_misses s f h ok)

theorem any_misses (h : History) (hs : f ≤ s) (ok : Good H xs) (p : Policy) :
    floor s f H xs ≤ total (worlds s f H h) (fun w => misses (schedule H xs p w)) := by
  rw [total, worlds_tree]
  exact lower h hs ok p

theorem paid (s f H : Nat) (h : History) (xs : List Use) (p : Use → History → Bool) :
    total (worlds s f H h) (fun w => failures (schedule H xs (active p) w)) =
    total (worlds s f H h) (fun w => misses (schedule H xs (active p) w)) :=
  total_congr _ (fun w _ => active_misses H xs p w)

/-- A controller can save attempts by idling. Complete each idle two ways,
apply the two universal bounds, and add. An idle costs one in this sum,
a failed attempt two. -/
theorem wait_tradeoff (h : History) (hs : f ≤ s) (ok : Good H xs) (p : Policy) :
    2 * floor s f H xs ≤
    total (worlds s f H h) (fun w => misses (schedule H xs p w)) +
    total (worlds s f H h) (fun w => failures (schedule H xs p w)) := by
  rw [Nat.two_mul, ← total_add]
  have joined := Nat.add_le_add (any_misses h hs ok (complete p false))
    (any_misses h hs ok (complete p true))
  rw [← total_add] at joined
  exact Nat.le_trans joined (Nat.le_of_eq (total_congr _ (fun w _ => idle_pair H p xs w)))

theorem admission_window (H : Nat) (xs : List Use) (z : Use) (p : Policy)
    (s f : Nat) (h : History) :
    total (worlds s f H h) (fun w => misses ((schedule H (xs ++ [z]) p w).take xs.length)) =
    total (worlds s f H h) (fun w => misses (schedule H xs p w)) :=
  total_congr _ (fun w _ => by rw [without_last])

theorem drop_floor (h : History) (hs : f ≤ s) (ok : Good H xs)
    (z : Use) (k : Nat) (p : Policy) :
    floor s f H xs ≤
    total (worlds s f H h) (fun w => drops k (schedule H (xs ++ [z]) p w)) +
    (s+f)^H * k := by
  have bound := (drop_bounds (worlds s f H h) (schedule H (xs ++ [z]) p) k xs.length
    (fun w _ => by simp [schedule_length])).2.1
  rw [admission_window, worlds_length] at bound
  exact Nat.le_trans (any_misses h hs ok p) bound

/-- A lower bound on the sum of dropped packets and paid failures, valid
even when every decision may defer. -/
theorem no_free_wait (h : History) (hs : f ≤ s) (ok : Good H xs)
    (z : Use) (k : Nat) (p : Policy) :
    2 * floor s f H xs ≤
    total (worlds s f H h) (fun w => drops k (schedule H (xs ++ [z]) p w)) +
    (s+f)^H * k + total (worlds s f H h) (fun w => failures (schedule H xs p w)) := by
  have bound := (drop_bounds (worlds s f H h) (schedule H (xs ++ [z]) p) k xs.length
    (fun w _ => by simp [schedule_length])).2.1
  rw [admission_window, worlds_length] at bound
  exact Nat.le_trans (wait_tradeoff h hs ok p) (Nat.add_le_add_right bound _)

theorem good_append (ok : Good H xs) (last : Valid H z) : Good H (xs ++ [z]) := by
  intro a ha
  rcases List.mem_append.mp ha with left | right
  · exact ok a left
  · rw [List.mem_singleton.mp right]
    exact last

/-- Two age profiles on the same horizon. The benchmark uses the
latest observed sign. The remote schedule is an arbitrary sequence of
history-dependent choices required to attempt one of the ports.
The assumption on the final failure mass is separate because the last
opportunity cannot affect drops. -/
theorem compare {ys : List Use} {u : Use} (h : History) (hs : f ≤ s)
    (ox : Good H xs) (oz : Valid H z) (oy : Good H ys) (ou : Valid H u)
    (same : ys.length = xs.length) (k : Nat)
    (headroom : (xs.length-k) * floor s f H ys + xs.length * ((s+f)^H * k) <
      xs.length * floor s f H xs)
    (work : floor s f H (ys ++ [u]) ≤ floor s f H (xs ++ [z]))
    (pos : 0 < floor s f H (xs ++ [z])) (p : Use → History → Bool) :
    Win (worlds s f H h) (schedule H (xs ++ [z]) (active p))
      (schedule H (ys ++ [u]) holdLast) k := by
  have er := any_misses h hs (good_append ox oz) (active p)
  have el := expected_misses s f h (good_append oy ou)
  apply sharp_win _ _ _ _ xs.length (fun w _ => by simp [schedule_length])
    (fun w _ => by simp [schedule_length, same])
  · rw [← same, admission_window, expected_misses s f h oy, same, worlds_length,
      admission_window]
    exact Nat.lt_of_lt_of_le headroom (Nat.mul_le_mul_left _ (any_misses h hs ox (active p)))
  · rw [paid, show holdLast = active (fun _ u => u.now) from rfl, paid, ←
        show holdLast = active (fun _ u => u.now) from rfl]
    rw [el]
    exact Nat.le_trans work er
  · rw [paid]
    exact Nat.lt_of_lt_of_le pos er

/-- A local transmitter knows yesterday's successful port from its own
previous choice and whether it was acknowledged, when the two ports
are complementary and there were no other causes of failure. -/
def decode (port ack : Bool) : Bool := if ack then port else !port

theorem decode_correct (port live : Bool) :
    decode port (decide (port = live)) = live := by
  cases port <;> cases live <;> rfl

end Remote

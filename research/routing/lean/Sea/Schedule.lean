import Sea.Forecast
import Sea.Capacity

/-!
# A physical transmission schedule from timestamped decisions

The state of a complementary cut at slot t is one bit. Each policy is
allowed *all* the channel history through t − age, even if the real
telemetry only samples it periodically. Other independent side information
or a random seed can be fixed in the policy beforehand. A schedule can
have different ages at different uses. A packet arrives at each use.
-/
namespace Remote

open Routing Forecast

/-- Repetitions represent integer likelihoods. This is a mathematical sample
space. The numerical bounds below never have to enumerate its elements. -/
def copies (xs : List History) : Nat → List History
  | 0 => []
  | n+1 => xs ++ copies xs n

def worlds (s f : Nat) : Nat → History → List History
  | 0, h => [h]
  | n+1, h => copies (worlds s f n (step h false)) s ++
    copies (worlds s f n (step h true)) f

private theorem add_sum (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons i as ih => simp only [List.cons_append, List.sum_cons, ih]; omega

private theorem copies_sum (xs : List History) (g : History → Nat) (n : Nat) :
    ((copies xs n).map g).sum = n * (xs.map g).sum := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, List.map_append, add_sum, ih, Nat.succ_mul, Nat.add_comm]

theorem worlds_tree (s f H : Nat) (h : History) (g : History → Nat) :
    ((worlds s f H h).map g).sum = tree s f H h g := by
  induction H generalizing h with
  | zero => simp [worlds, tree]
  | succ n ih => rw [worlds, List.map_append, add_sum, copies_sum, copies_sum, ih, ih, tree]

theorem worlds_length (s f H : Nat) (h : History) :
    (worlds s f H h).length = (s+f)^H := by
  rw [← tree_mass s f H h, ← worlds_tree]
  generalize worlds s f H h = ws
  induction ws with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

structure Use where
  time : Nat
  age : Nat
  deriving DecidableEq, Repr

def Valid (H : Nat) (x : Use) : Prop := x.age ≤ x.time ∧ x.time ≤ H

def Good (H : Nat) (xs : List Use) : Prop := ∀ x ∈ xs, Valid H x

def feedback (x : Use) : Use := ⟨x.time, 1⟩

/-- The complete controller for each use may have its own decision function. -/
abbrev Policy := Use → History → Option Bool

def play (a : Option Bool) (b : Bool) : Slot :=
  match a with
  | none => .idle
  | some j => if j = b then .hit else .fail

def readout (H : Nat) (p : Policy) (x : Use) (w : History) : Option Bool :=
  p x (rewind (H - x.time + x.age) w)

def current (H : Nat) (x : Use) (w : History) : Bool :=
  (rewind (H - x.time) w).now

def event (H : Nat) (p : Policy) (x : Use) (w : History) : Slot :=
  play (readout H p x w) (current H x w)

def schedule (H : Nat) (xs : List Use) (p : Policy) (w : History) : List Slot :=
  xs.map fun x => event H p x w

def holdLast : Policy := fun _ u => some u.now

def active (p : Use → History → Bool) : Policy := fun x u => some (p x u)

def loss (H : Nat) (p : Policy) (x : Use) (w : History) : Nat :=
  miss (readout H p x w) (current H x w)

theorem schedule_length (H : Nat) (xs : List Use) (p : Policy) (w : History) :
    (schedule H xs p w).length = xs.length := List.length_map _

theorem without_last (H : Nat) (xs : List Use) (z : Use) (p : Policy) (w : History) :
    (schedule H (xs ++ [z]) p w).take xs.length = schedule H xs p w := by
  rw [schedule, ← List.map_take, List.take_left]; rfl

theorem active_misses (H : Nat) (xs : List Use) (p : Use → History → Bool) (w : History) :
    failures (schedule H xs (active p) w) = misses (schedule H xs (active p) w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change failures (event H (active p) x w :: schedule H xs (active p) w) =
      misses (event H (active p) x w :: schedule H xs (active p) w)
    simp only [event, play, readout, active]
    split <;> simp only [misses, failures, ih]

theorem miss_cons (H : Nat) (p : Policy) (x : Use) (xs : List Use) (w : History) :
    misses (schedule H (x :: xs) p w) = loss H p x w + misses (schedule H xs p w) := by
  change misses (play (readout H p x w) (current H x w) :: schedule H xs p w) = _
  unfold loss
  cases readout H p x w with
  | none => simp [misses, play, miss, Nat.add_comm]
  | some a =>
    by_cases eq : a = current H x w <;> simp [eq, play, misses, miss, Nat.add_comm]

/-- Cumulative Bayes error in units of full-horizon world mass. -/
def floor (s f H : Nat) (xs : List Use) : Nat :=
  (xs.map fun x => (s+f)^(H-x.age) * wrong s f x.age).sum

theorem floor_cons (s f H : Nat) (x : Use) (xs : List Use) :
    floor s f H (x::xs) = (s+f)^(H-x.age) * wrong s f x.age + floor s f H xs := by
  simp only [floor, List.map_cons, List.sum_cons]

theorem risk_cons (s f H : Nat) (h : History) (p : Policy) (x : Use) (xs : List Use) :
    tree s f H h (fun w => misses (schedule H (x :: xs) p w)) =
    tree s f H h (loss H p x) + tree s f H h (fun w => misses (schedule H xs p w)) := by
  simp only [miss_cons, tree_add]

/-- Complete an idle instruction by always using one fixed physical port. -/
def complete (p : Policy) (b : Bool) : Policy :=
  fun x u => some ((p x u).getD b)

theorem idle_pair (H : Nat) (p : Policy) (xs : List Use) (w : History) :
    misses (schedule H xs (complete p false) w) + misses (schedule H xs (complete p true) w) =
    misses (schedule H xs p w) + failures (schedule H xs p w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh : loss H (complete p false) x w + loss H (complete p true) x w =
        loss H p x w + failures [event H p x w] := by
      unfold loss event readout complete
      cases p x (rewind (H-x.time+x.age) w) with
      | none => cases current H x w <;> decide +revert
      | some b => cases current H x w <;> cases b <;> decide +revert
    have hf : failures (schedule H (x::xs) p w) =
        failures [event H p x w] + failures (schedule H xs p w) := by
      change failures (event H p x w :: schedule H xs p w) = _
      cases event H p x w <;> simp [failures, Nat.add_comm]
    rw [miss_cons, miss_cons, miss_cons, hf]
    omega

end Remote

import Sea.Capacity

/-!
Recover the five paired traces from the working link and the selected route.
The type fixes the two schedules to the same length. `off` in the first
schedule means neither link is up. In the second it means no attempt.
As in `Sea.Capacity`, the physical capacity is `k + 1`.
-/

namespace Routing.Recovery

inductive Link where
  | a | b | off
  deriving DecidableEq

open Link

def outcome (up choice : Link) : Slot :=
  if choice = off then .idle else if choice = up then .hit else .fail

/-- Drops, deliveries, failed attempts, total attempts including recovery. -/
abbrev Counts := Nat × Nat × Nat × Nat

def tally (k : Nat) (xs : List Slot) : Counts :=
  (drops k xs, delivered k xs, failures xs, attempts k xs)

/-- Always A, then the specified alternative on the same working links. -/
def paired {n : Nat} (k : Nat) (up alternative : Vector Link n) : Counts × Counts :=
  let links := up.toArray.toList
  (tally k (links.map (fun l => outcome l a)),
   tally k (List.zipWith outcome links alternative.toArray.toList))

theorem advantage :
    paired 1 #[b,b,b,b,b].toVector #[a,b,b,b,b].toVector =
      ((3,2,5,7), (0,5,1,6)) := by decide +kernel

theorem buffer_boundary :
    paired 4 #[b,b,b,b,b].toVector #[a,b,b,b,b].toVector =
      ((0,5,5,10), (0,5,1,6)) := by decide +kernel

theorem equal_delay :
    paired 1 #[b,b,b,b,b].toVector #[a,a,a,a,a].toVector =
      ((3,2,5,7), (3,2,5,7)) := by decide +kernel

theorem no_bypass :
    paired 1 #[off,off,off,off,off].toVector #[a,off,off,off,off].toVector =
      ((3,2,5,7), (3,2,1,3)) := by decide +kernel

theorem flicker :
    paired 1 #[b,a,a,a,a].toVector #[a,b,b,b,b].toVector =
      ((0,5,1,6), (3,2,5,7)) := by decide +kernel

end Routing.Recovery

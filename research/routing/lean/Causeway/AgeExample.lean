import Sea.AgeDecision

/-! A working centre competing with a pair of leaves. -/
namespace Routing.AgeExample
open Routing.AgeDecision

inductive Leaves where
  | neither | left | right | both

open Leaves

def pair : Leaves → Nat
  | neither => 0
  | left | right => 1
  | both => 2

/-- True selects the leaves and false selects the centre. -/
def star : Experiment Leaves Bool where
  reward a x := if a then pair x else 1
  best x := max 1 (pair x)
  bound a x := by cases x <;> cases a <;> decide
  attain x := by
    cases x
    · exact ⟨false, rfl⟩
    · exact ⟨false, rfl⟩
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

def worlds := [neither, left, right, both]

theorem gain (μ : Leaves → Nat) :
    total star.best μ worlds =
      max (total (star.reward false) μ worlds) (total (star.reward true) μ worlds)
      + min (μ neither) (μ both) := by
  simp [worlds, total, star, pair, show max 1 2 = (2 : Nat) from rfl]
  omega

theorem no_common (μ : Leaves → Nat) (h0 : 0 < μ neither) (h1 : 0 < μ both) :
    ¬ ∃ a, total star.best μ worlds = total (star.reward a) μ worlds := by
  rw [common]
  rintro ⟨a, ha⟩
  cases a
  · exact (by decide : star.reward false both ≠ star.best both)
      (ha both (by simp [worlds]) h1)
  · exact (by decide : star.reward true neither ≠ star.best neither)
      (ha neither (by simp [worlds]) h0)

/-- A quiet, live centre and a copy posterior of 2/3 give masses [1,1,1,9]/12. -/
def quiet (x : Leaves) : Nat := match x with
  | both => 9
  | _ => 1

theorem dependent :
    total star.best quiet worlds = 21 ∧ total (star.reward true) quiet worlds = 20 ∧
    total (star.reward false) quiet worlds = 12 ∧
    (quiet neither + quiet left) * (quiet neither + quiet right) < 12 * quiet neither := by
  decide

/-- Copy two live reports with probability 1/2, otherwise redraw fair bits.
Use mass 16, eight copies and two of each fresh outcome. -/
theorem series_joint :
    (8 + 2) * 16 > (8 + 2 + 2) * (8 + 2 + 2) := by decide

end Routing.AgeExample

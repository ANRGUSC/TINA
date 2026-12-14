import Sea.RateProbe

/-!
# Stationary price certificates when idling preserves the installed lane

Use a common positive scale for the unit, price, mean score and values.
A first-slot idle tests just the residents and loses one of three offers.
-/

namespace Routing.Idle
open RateProbe Three

structure Line where
  unit : Int
  price : Int
  score : Int
  v : Values
  u : Values
  m₁ : Int
  m₂ : Int

/-- The fresh first-slot average is u.a for zero or one tested exit,
m₁ for two and m₂ for three. The last four comparisons handle histories
without a successful test since the most recent draw. -/
structure Supports (s : Line) : Prop where
  positive : 0 < s.unit ∧ 0 < s.price
  gaps : s.v.a ≤ s.v.b ∧ s.v.b ≤ s.v.c ∧ s.v.c ≤ s.v.d
  conditional : Mean s.v s.u
  drawn : Draw s.v s.m₁ s.m₂
  liveZero : s.score + s.v.a ≤ -s.price + s.u.a
  liveOne : s.score + s.v.b ≤ s.unit - s.price + s.m₁
  liveTwo : s.score + s.v.c ≤ 2*s.unit - s.price + s.m₂
  idleOne : 3*(s.score + s.v.b) ≤ 3*s.unit - 2*s.price + 3*s.u.a
  idleTwo : 3*(s.score + s.v.c) ≤ 6*s.unit - 2*s.price + 3*s.m₁
  waitZero : s.score ≤ 0
  waitOne : s.score + s.u.b ≤ s.unit + s.u.a
  waitTwo : s.score + s.u.c ≤ 2*s.unit + s.m₁
  waitThree : s.score + s.u.d ≤ 3*s.unit + s.m₂

/-- Idling on the first slot keeps every resident's test in the fresh mean. -/
theorem idle_mean {s : Line} (ok : Supports s) (q : M) :
    total (result s.v s.u q) = row s.v s.u (Epoch.pop q) :=
  fresh ok.conditional q

/-- All coordinates of a vertex share denominator n. -/
structure Point where
  n : Int
  y : Int
  f : Int

def tight (s : Line) (p : Point) : Prop :=
  s.unit*p.f = s.price*p.y + s.score*p.n

def origin : Point := ⟨1,0,0⟩
def fixed : Point := ⟨2,1,1⟩
def skipBoth : Point := ⟨24576,19423,19539⟩
def skipTwo : Point := ⟨1536,1403,1479⟩
def serve : Point := ⟨3872,3751,4233⟩

def first : Line :=
  ⟨576,576,0,⟨0,768,1584,2832⟩,⟨576,1152,1792,2832⟩,816,1191⟩
def second : Line :=
  ⟨21405,21753,-174,⟨0,28656,59016,108888⟩,⟨21579,43158,67328,108888⟩,30534,44499⟩
def third : Line :=
  ⟨704,960,-199,⟨0,1024,2048,3872⟩,⟨761,1522,2352,3872⟩,1081,1561⟩
def fourth : Line :=
  ⟨5808,13680,-6903,⟨0,8448,18816,38304⟩,⟨6777,13554,22064,38304⟩,9417,13977⟩

theorem lines : Supports first ∧ Supports second ∧ Supports third ∧ Supports fourth := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> first | decide | constructor <;> decide

theorem vertices :
    (tight first origin ∧ tight first fixed) ∧
    (tight second fixed ∧ tight second skipBoth) ∧
    (tight third skipBoth ∧ tight third skipTwo) ∧
    (tight fourth skipTwo ∧ tight fourth serve) := by
  unfold tight
  decide

theorem ordered :
    first.price*second.unit < second.price*first.unit ∧
    second.price*third.unit < third.price*second.unit ∧
    third.price*fourth.unit < fourth.price*third.unit ∧
    fixed.y*skipBoth.n < skipBoth.y*fixed.n ∧
    skipBoth.y*skipTwo.n < skipTwo.y*skipBoth.n ∧
    skipTwo.y*serve.n < serve.y*skipTwo.n := by decide

end Routing.Idle

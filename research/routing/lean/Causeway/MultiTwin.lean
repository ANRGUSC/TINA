import Sea.MultiDrift

/-!
# Two K₂,₃ groups on one fair redraw clock

The joint price is 222785631931/425264384000 for (63/50)y−f.
The compulsory plan retains two slots. All later tests are optional on
the fresh branch. The copy branch gets an upper bound for all ten slots.
-/

namespace Routing.MultiTwin

open MultiDrift

/-- The order is 00, 10, 11, 20, 21, 22, 30, 31, 32, 33.
Each pair gives the number of marked labels and their failures. -/
abbrev Mark := Fin 10
abbrev State := Mark × Mark

def seen (s : Mark) : Nat := [0,1,1,2,2,2,3,3,3,3].get s
def failed (s : Mark) : Nat := [0,0,1,0,1,2,0,1,2,3].get s
def live (s : Mark) : Nat := seen s - failed s

/-- The first bit selects the group and the second is the old outcome.
Each occurrence in the list represents a different label. -/
abbrev Test := Bool × Bool

def next (up : Bool) (s : Mark) : Mark :=
  if up then [1,3,4,6,7,8,6,7,8,9].get s
  else [2,4,5,7,8,9,6,7,8,9].get s

def step (up : Bool) (s : State) (i : Test) : State :=
  if i.1 then (s.1, next up s.2) else (next up s.1, s.2)

def untested (s : State) (i : Test) : Prop :=
  seen (if i.1 then s.2 else s.1) < 3

def known (s : State) : Nat := seen s.1 + seen s.2

theorem capacity (s : State) : known s ≤ 6 := by
  have h : ∀ a : Mark, seen a ≤ 3 := by decide +kernel
  exact Nat.add_le_add (h s.1) (h s.2)

theorem advance (s : State) (i : Test) (h : untested s i) :
    known s < known (step true s i) ∧ known s < known (step false s i) := by
  have t : ∀ (u : Bool) (a : Mark), seen a < 3 → seen a < seen (next u a) := by decide +kernel
  cases i with
  | mk side old =>
    cases side
    · exact ⟨Nat.add_lt_add_right (t true s.1 h) _, Nat.add_lt_add_right (t false s.1 h) _⟩
    · exact ⟨Nat.add_lt_add_left (t true s.2 h) _, Nat.add_lt_add_left (t false s.2 h) _⟩

/-- Each group specifies the number of marked live labels admitted on
opening, then additional distinct live labels admitted in slot two. -/
abbrev Pick := Fin 3 × Fin 3
abbrev Action := Pick × Pick

def valid (s : Mark) (a : Pick) : Prop := a.1.val + a.2.val ≤ live s

def opening (side : Bool) (s : Mark) (a : Pick) : List Test :=
  List.replicate (failed s) (side, false) ++ List.replicate a.1.val (side, true)

def batches (s : State) (a : Action) : List (List Test) :=
  [opening false s.1 a.1 ++ opening true s.2 a.2,
   List.replicate a.1.2.val (false, true) ++ List.replicate a.2.2.val (true, true)]

theorem length (s : State) (a : Action) (h : valid s.1 a.1 ∧ valid s.2 a.2) :
    (batches s a).flatten.length ≤ 6 := by
  have t : ∀ b : Mark, failed b + live b ≤ 3 := by decide +kernel
  have h₁ := t s.1
  have h₂ := t s.2
  unfold valid at h
  simp [batches, opening]
  omega

/-- On the remaining eight slots the controller can use all marked
live labels up to rank two. All current failures retry every slot. -/
def admits (s : Mark) (a : Pick) : Nat :=
  a.1.val + min 2 (a.1.val + a.2.val) + 8 * min 2 (live s)

def den : Int := 425264384000
def num : Int := 222785631931

def reward (s : State) (a : Action) : Int :=
  64 * 850528768 * (63 * ((admits s.1 a.1 : Int) + admits s.2 a.2) -
                     500 * ((failed s.1 : Int) + failed s.2))

/-- Copy scores in thousandths. At 21 take the mean of 31 and 32.
Shorter prefixes also complete to at least two tests. -/
def score (a : Mark) : Int :=
  [262,1392,-868,2520,264,-2000,2520,1394,-866,-3000].get a

/-- Equal fresh costs share a row. The first two rows are averages
for the incomplete counts, the last four are settled counts. -/
def row (a : Mark) : Fin 6 := [0,0,0,2,1,2,2,3,4,5].get a

def cost (i j : Fin 6) : Int :=
  let rows : List (List Int) :=
    [[52905285,79248186,26562384,26341200,132155172,60292226428],
     [79248186,105371604,53124768,52682400,158060808,60305289784],
     [26562384,53124768,0,0,106249536,60279163072],
     [26341200,52682400,0,0,105364800,60279163072],
     [132155172,158060808,106249536,105364800,210756816,60331416496],
     [60292226428,60305289784,60279163072,60279163072,60331416496,120556556240]]
  (rows.get i)[j.val]?.getD 0

def value (s : State) : Int :=
  425264384 * (score s.1 + score s.2) - num - cost (row s.1) (row s.2)

theorem initial : value (0,0) = 0 := by decide +kernel

theorem bounded (s : State) : -7*den ≤ value s ∧ value s ≤ 7*den := by
  have t : ∀ a b : Mark, -7*den ≤ value (a,b) ∧ value (a,b) ≤ 7*den := by decide +kernel
  exact t s.1 s.2

theorem probe (s : State) (i : Test) (h : untested s i) :
    value (step true s i) + value (step false s i) ≤ 2 * value s := by
  have t : ∀ (a b : Mark) (c : Bool), seen (if c then b else a) < 3 →
      value (step true (a,b) (c,false)) + value (step false (a,b) (c,false)) ≤
        2 * value (a,b) := by decide +kernel
  exact t s.1 s.2 i.1 h

/-- A one-failure trigger is a free continuation in either group. -/
theorem mixed : ∀ (b : Mark) (c : Bool),
    let s := if c then (b, (4 : Mark)) else ((4 : Mark), b)
    value (step true s (c,false)) + value (step false s (c,false)) =
      2 * value s := by decide +kernel

def graph (P Q : Nat) (red : 0 < Q) : Model State Test Action where
  d := 6
  P := P
  Q := Q
  U := 1
  D := 1
  redraw := red
  bits := by decide +kernel
  B := 64 * 425264384000 * 6
  start := (0,0)
  known := known
  untested := untested
  hit := step true
  miss := step false
  advance := advance
  capacity := capacity
  old := fun _ i => i.2
  legal := fun s a => valid s.1 a.1 ∧ valid s.2 a.2
  batches := batches
  reward := reward

def fresh (s : State) (a : Action) : Int :=
  Plan.weight (step true) (step false) value (0,0) 6 (Plan.schedule Prod.snd (batches s a))

set_option maxHeartbeats 10000000 in
theorem allRows : ∀ (l r : Mark) (x y z w : Fin 3),
    x.val + y.val ≤ live l → z.val + w.val ≤ live r →
    reward (l,r) ((x,y),(z,w)) + fresh (l,r) ((x,y),(z,w)) ≤
      64*num + 64*value (l,r) := by decide +kernel

/-- The optimal schedule on a copy, ordered as in Mark. -/
def serve (s : Mark) : Pick :=
  [(0,0),(1,0),(0,0),(2,0),(1,0),(0,0),(2,0),(1,1),(0,1),(0,0)].get s

def settled (s : Mark) : Bool :=
  seen s == 3 || (seen s == 2 && failed s != 1)

set_option maxHeartbeats 2000000 in
/-- Equality includes the joint match from 32,32 and the fifth
comparison from 32,33. The mixed probes on other branches are free. -/
theorem tight : ∀ l r : Mark, settled l → settled r →
    let a := (serve l, serve r)
    (serve l).1.val + (serve l).2.val ≤ live l ∧
    (serve r).1.val + (serve r).2.val ≤ live r ∧
    reward (l,r) a + fresh (l,r) a = 64*num + 64*value (l,r) := by decide +kernel

theorem counts : ∀ a : Mark, seen a < 3 →
    seen (next true a) = seen a + 1 ∧ seen (next false a) = seen a + 1 ∧
    failed (next true a) = failed a ∧ failed (next false a) = failed a + 1 := by
  decide +kernel

/-- Integer score of an epoch, scaled by 64 times den. -/
def paid (A F J : Int) : Int := 64 * 850528768 * (63*A - 50*(F+J))

theorem copy_bound (s : State) (a : Action) {A F J : Int}
    (offered : A ≤ (admits s.1 a.1 : Int) + admits s.2 a.2)
    (failures : F = 10 * ((failed s.1 : Int) + failed s.2)) (rejects : 0 ≤ J) :
    paid A F J ≤ reward s a := by
  unfold paid reward
  omega

theorem exceptional {A F J : Int} (slots : A ≤ 40) (fail : 0 ≤ F) (rejects : 0 ≤ J) :
    paid A F J ≤ 64*425264384000*6 := by
  unfold paid
  omega

def certificate (P Q : Nat) (red : 0 < Q) : Certificate (graph P Q red) where
  g := 64*num
  M := 64*425264384000*7
  V := fun s => 64*value s
  W := fresh
  bounded := by
    intro s
    have h := bounded s
    unfold den at h
    omega
  probe := by
    intro s i h
    have t := probe s i h
    change (1 : Int)*(64*value (step true s i)) + 1*(64*value (step false s i)) ≤
      (1+1)*(64*value s)
    omega
  mean := by
    intro s a h
    exact Mean.fair (G := graph P Q red) (s := (0,0)) (V := value) (old := Prod.snd)
      rfl rfl (length s a h)
  settled := by
    intro s a h
    exact allRows s.1 s.2 a.1.1 a.1.2 a.2.1 a.2.2 h.1 h.2

/-- The integer-mass upper bound for every history represented by the
two-slot relaxation. Its transient terms vanish as r → 0 and Er → ∞. -/
theorem finite {P Q E m : Nat} {red : 0 < Q} {s : State} {w : Int}
    (run : history (graph P Q red) E s m w) :
    let d : Int := (P : Int) + Q
    let C := 64 * (20*den + num)
    d*Q*w ≤ m*(E*(d*Q*(64*num) + (Q : Int)*Q*C*7) +
      (2*(d*d)*(64*den*7) + d*Q*C*6)) := by
  let c := certificate P Q red
  have fee : c.C = 64 * (20*den + num) := by
    change ((64*425264384000*6 : Nat) : Int) + ((64*num).natAbs : Int) +
      2*((64*425264384000*7 : Nat) : Int) = _
    decide +kernel
  have cap : (c.M : Int) = 64*den*7 := by
    change ((64*425264384000*7 : Nat) : Int) = _
    decide +kernel
  have h := c.finite run
  rw [fee, cap] at h
  exact h

theorem strict :
    67*den < 128*num ∧ 8000*num = 4191*den + 8000*252763 ∧ 250*num < 131*den := by
  decide +kernel

end Routing.MultiTwin

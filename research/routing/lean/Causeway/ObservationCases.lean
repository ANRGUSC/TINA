import Sea.Telemetry
import Sea.Forecast

/-!
# Five slot-12 routing calculations

Each alternative is a two-edge path with a publicly known entry backlog q.
There is room for the tagged packet (entry capacity 3, exit empty with capacity 1).
The sign of an exit is bad exactly when true. One step retains it with probability
1/2, otherwise draws a fair sign. Hence the stay/flip weights on the forecast tree
are 3 and 1. Backlogs and schedules carry no state information. In the independent
cases, different exits have independent innovations and stationary fair signs.
The shared case instead counts events on one history tree.

These are conditional cost and decision calculations for one commitment. Only
the last example targets elapsed travel time. There is no intervening traffic,
replanning, or congestion equilibrium in these examples.
-/

namespace ControllerExamples

open Routing.Telemetry Forecast Pressure

inductive Branch where
  | A | B | D | E

def reporter : Branch → Point
  | .A => .A
  | .B => .B
  | .D => .D
  | .E => .E

def upstream : Branch → Nat
  | .A => 3
  | .B | .D => 1
  | .E => 2

/-- All four phases yield samples. The extra slot is the controller's reply. -/
theorem available (i : Branch) :
    ∀ p : Fin 4, (age (four p) 12 (upstream i + 1)).isSome = true := by
  cases i <;> decide

def lag (i : Branch) (p : Fin 4) : Nat :=
  (age (four p) 12 (upstream i + 1)).get (available i p)

/-- Certify every phase used below against the actual directed control graph. -/
theorem graph_lag (i : Branch) (p : Fin 4) :
    (graphLatest Wire (reporter i) .C .src 0 (four p) 12).map (12 - ·) = some (lag i p) := by
  have up : SourceCost Wire (reporter i) .C (upstream i) := by
    cases i
    · exact .hop (.hop (.hop .start Wire.au) Wire.uv) Wire.vc
    · exact .hop .start Wire.bc
    · exact .hop .start Wire.dc
    · exact .hop (.hop .start Wire.ev) Wire.vc
  unfold graphLatest
  rw [via_min (wire_min up) (wire_min (.hop .start Wire.cs))]
  exact (Option.some_get (available i p)).symm

/-- All prediction horizons used here are at most seven. Scale the event
mass at horizon h by 4^(7-h) to compare scores on a common denominator. -/
def mass : Nat := 4^7

def badMass (h : Nat) (seen : Bool) : Nat :=
  4^(7-h) * (if seen then right 3 1 h else wrong 3 1 h)

def score (k q h : Nat) (seen : Bool) : Nat :=
  mass * (2 + q) + k * badMass h seen

def plug (k q : Nat) (seen : Bool) : Nat :=
  2 + q + if seen then k else 0

/-- The scaled score is the exact conditional cost on all continuations
of any observed history, including an arbitrary past before the report. -/
theorem score_exact (k q h : Nat) (short : h ≤ 7) (obs : History) :
    4^h * score k q h obs.now =
      mass * tree 3 1 h obs (fun u => 2 + q + k * miss (some false) u.now) := by
  have bad : tree 3 1 h obs (fun u => miss (some false) u.now) =
      (if obs.now then right 3 1 h else wrong 3 1 h) := by
    cases seen : obs.now
    · simpa only [seen, Bool.false_eq_true, ↓reduceIte] using (binary_losses 3 1 h obs).1
    · simpa only [seen, Bool.not_true, ↓reduceIte] using (binary_losses 3 1 h obs).2
  rw [tree_add _ _ _ _ (fun _ => 2 + q) (fun u => k * miss (some false) u.now),
      tree_const, tree_scale, bad]
  have scale : mass = 4^(7-h) * 4^h := by
    rw [← Nat.pow_add, Nat.sub_add_cancel short]; rfl
  unfold score badMass
  rw [scale, Nat.mul_add, Nat.mul_add _ ((3+1)^h * (2+q))]
  change _ = _ * (4^h * (2 + q)) + _
  congr 1 <;> ac_rfl

/-! ## 1. Equal average ages on the same pair of exits -/

/-- Divide by 2 * mass to average over the two links. -/
def errorSum (a b : Nat) : Nat := badMass a false + badMass b false

/-- With independent errors, subtract the product of correct masses.
The denominator is mass squared. -/
def eitherError (a b : Nat) : Nat := mass^2 - badMass a true * badMass b true

/-- Sum the least expected score for each of four equally likely report
pairs. Both backlogs are zero. The denominator is 4 * mass. -/
def optimalSum (a b : Nat) : Nat :=
  let best := fun x y => min (score 16 0 a x) (score 16 0 b y)
  best false false + best false true + best true false + best true true

/-- Exact fractions by cross multiplication, in the order (2,4), (3,3),
(2,5), (3,4). The phases are the only change on a fixed control graph. -/
theorem pair_values :
    let a := lag .B 2
    let b := lag .E 0
    let c := lag .B 1
    let d := lag .E 1
    let e := lag .E 3
    [a,b,c,d,e] = [2,4,3,3,5] ∧
    64 * errorSum a b = 27 * (2 * mass) ∧
    16 * errorSum c d = 7 * (2 * mass) ∧
    128 * errorSum a e = 55 * (2 * mass) ∧
    64 * errorSum c b = 29 * (2 * mass) ∧
    256 * eitherError a b = 171 * mass^2 ∧
    256 * eitherError c d = 175 * mass^2 ∧
    512 * eitherError a e = 347 * mass^2 ∧
    512 * eitherError c b = 359 * mass^2 ∧
    optimalSum a b = 9 * (4 * mass) ∧
    2 * optimalSum c d = 19 * (4 * mass) ∧
    optimalSum a e = 9 * (4 * mass) ∧
    2 * optimalSum c b = 19 * (4 * mass) := by decide

/-- Both comparisons have equal mean ages. In the second comparison
both schedules have unequal ages. Each of the three risk comparisons is strict. -/
theorem equal_means :
    let a := lag .B 2
    let b := lag .E 0
    let c := lag .B 1
    let d := lag .E 1
    let e := lag .E 3
    a + b = c + d ∧ a + e = c + b ∧ a < e ∧ c < b ∧
    errorSum a b < errorSum c d ∧ eitherError a b < eitherError c d ∧
    optimalSum a b < optimalSum c d ∧
    errorSum a e < errorSum c b ∧ eitherError a e < eitherError c b ∧
    optimalSum a e < optimalSum c b := by decide

/-! ## 2. Three alternatives A, B and D -/

structure Scores where
  a : Nat
  b : Nat
  d : Nat
  deriving DecidableEq

def Scores.scale (s : Scores) (n : Nat) : Scores := ⟨n * s.a, n * s.b, n * s.d⟩

/-- A score function takes the backlog, age and reported bad indicator. -/
def routes (f : Nat → Nat → Bool → Nat) : Scores :=
  ⟨f 1 (lag .A 3) false, f 2 (lag .B 2) false, f 0 (lag .D 2) true⟩

def localCost : Scores := routes fun q _ _ => q

def staleCost (k : Nat) : Scores := routes fun q _ x => plug k q x

def snapshot (k : Nat) : Scores := routes (score k)

/-- Local picks D, the plug-in shortest path picks A, and the least
posterior score is B. Excess expected costs are 3/4 for A and 2 for D. -/
theorem distinct_choices :
    let u := localCost
    let v := staleCost 16
    let w := snapshot 16
    [lag .A 3, lag .B 2, lag .D 2] = [5,2,2] ∧
    u = ⟨1,2,0⟩ ∧ u.a < 3 ∧ u.b < 3 ∧ u.d < 3 ∧
    u.d < u.a ∧ u.d < u.b ∧
    v = ⟨3,4,18⟩ ∧ v.a < v.b ∧ v.a < v.d ∧
    w.scale 4 = Scores.scale ⟨43,40,48⟩ mass ∧ w.b < w.a ∧ w.b < w.d ∧
    4 * (w.a - w.b) = 3 * mass ∧ w.d - w.b = 2 * mass := by decide

/-! ## 3. An optimal plug-in decision -/

theorem equal_age_case :
    let a := lag .B 1
    let b := lag .E 1
    a = b ∧ a = 3 ∧ 0 < badMass a false ∧
    plug 16 0 false = 2 ∧ plug 16 0 true = 18 ∧
    score 16 0 a false = 9 * mass ∧ score 16 0 b true = 11 * mass ∧
    plug 16 0 false < plug 16 0 true ∧ score 16 0 a false < score 16 0 b true := by
  decide

/-- With equal horizons and equal backlogs, every pair of reports has
the same weak ordering, including ties, for every positive penalty. -/
theorem equal_age_order (k q h : Nat) (hk : 0 < k) (x y : Bool) :
    plug k q x ≤ plug k q y ↔ score k q h x ≤ score k q h y := by
  have gap : wrong 3 1 h < right 3 1 h := by
    rw [parity_gap 3 1 h (by decide)]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  have worse : score k q h false < score k q h true :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left gap (Nat.pow_pos (by decide : 0 < 4))) hk) _
  have raw : plug k q false < plug k q true := by simp [plug, hk]
  cases x <;> cases y <;> omega

/-! ## 4. Two reporters of a single process -/

/-- Condition first on G at A's timestamp, then count histories with X
at B's timestamp. The second count also requires X at forwarding. -/
def sharedCount (requireBad : Bool) : Nat :=
  tree 3 1 (lag .A 3) ⟨false, []⟩ fun u =>
    miss (some false) (rewind (lag .B 2) u).now *
      (if requireBad then miss (some false) u.now else 1)

/-- The observed pair has prior probability 7/32 (the initial G has
probability 1/2). Conditional probability of a bad exit is exactly 5/8.
Cross multiplication links the latter to the newer report's forecast. -/
theorem shared_posterior :
    let evidence := sharedCount false
    let bad := sharedCount true
    let b := lag .B 2
    freshest [some (lag .A 3), some b] id = some b ∧
    0 < evidence ∧ 32 * evidence = 7 * (2 * 4^(lag .A 3)) ∧
    8 * bad = 5 * evidence ∧ mass * bad = evidence * badMass b true := by decide

/-- Pretending A and B are independent selects A. Both exits use the
5/8 posterior in the shared case, so the shorter backlog wins. -/
theorem shared_reversal :
    let naiveA := score 16 1 (lag .A 3) false
    let actualA := score 16 1 (lag .B 2) true
    let b := score 16 0 (lag .B 2) true
    4 * naiveA = 43 * mass ∧ b = 12 * mass ∧ actualA = 13 * mass ∧
    naiveA < b ∧ b < actualA := by decide

/-! ## 5. Travel time with a FIFO entry -/

/-- Each packet ahead takes one slot, then one more slot for this packet.
The exit service duration is set by the sign at service start. -/
def travel (k : Nat) : Scores := routes fun q h x => score k q (h + (q + 1)) x

/-- The prediction horizon includes the entry delay. A is optimal by
1/16 at penalty 16. At 128 the expected-time optimum changes to B,
while plug-in selects A and the shortest queue remains D. -/
theorem fifo_choices :
    let horizons := routes fun q h _ => h + (q + 1)
    let short := travel 16
    let long := travel 128
    let stale := staleCost 128
    horizons = ⟨7,5,3⟩ ∧
    short.scale 16 = Scores.scale ⟨175,188,176⟩ mass ∧
    short.a < short.b ∧ short.a < short.d ∧ 16 * (short.d - short.a) = mass ∧
    long.scale 2 = Scores.scale ⟨133,132,148⟩ mass ∧
    long.b < long.a ∧ long.b < long.d ∧
    stale = ⟨3,4,130⟩ ∧ stale.a < stale.b ∧ stale.a < stale.d ∧
    localCost.d < localCost.a ∧ localCost.d < localCost.b := by decide

end ControllerExamples

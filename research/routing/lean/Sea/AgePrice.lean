import Std

/-!
# Prices for queues and advance mask information

Use s/d and q/d for the marginal bounds and t/e for the conditional
success floor. All expected counts share one further denominator.
The comparisons are cross products, so there is no rounded division.
-/

namespace Routing.AgePrice

/-- Eliminate the expected counts k and z of later successes and failures. -/
theorem matroidPrice {s q d t u e f y z k : Nat}
    (marginal : s + q = d) (cond : t + u = e)
    (opening : d * f ≤ q * (f + y) + d * z)
    (later : t * z ≤ u * k) (rank : d * k ≤ q * y) :
    s * t * f ≤ e * q * y := by
  have first : s * f ≤ q * y + d * z := by
    rw [show d * f = s * f + q * f by rw [← marginal, Nat.add_mul],
        Nat.mul_add] at opening
    omega
  calc
    s * t * f = t * (s * f) := by ac_rfl
    _ ≤ t * (q * y + d * z) := Nat.mul_le_mul_left _ first
    _ = t * (q * y) + d * (t * z) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ t * (q * y) + d * (u * k) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ later) _
    _ = t * (q * y) + u * (d * k) := by ac_rfl
    _ ≤ t * (q * y) + u * (q * y) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ rank) _
    _ = e * q * y := by rw [← Nat.add_mul, cond, Nat.mul_assoc]

/-- A test separates live and dead outcomes. A mix combines histories
without making a test. Leaves carry unnormalized masses. -/
inductive Tests where
  | stop (mass : Nat)
  | mix (left right : Tests)
  | test (live dead : Tests)

namespace Tests

def weight : Tests → Nat
  | .stop n => n
  | .mix l r | .test l r => l.weight + r.weight

def successes : Tests → Nat
  | .stop _ => 0
  | .mix l r => l.successes + r.successes
  | .test l r => l.weight + (l.successes + r.successes)

def failures : Tests → Nat
  | .stop _ => 0
  | .mix l r => l.failures + r.failures
  | .test l r => r.weight + (l.failures + r.failures)

def Floor (t e : Nat) : Tests → Prop
  | .stop _ => True
  | .mix l r => l.Floor t e ∧ r.Floor t e
  | .test l r => t * (l.weight + r.weight) ≤ e * l.weight ∧
      l.Floor t e ∧ r.Floor t e

/-- Conditional bounds at the visited nodes suffice, including for
outcome-dependent choices of the next test or stopping time. -/
theorem charge {t u e : Nat} (cond : t + u = e) (x : Tests) (h : x.Floor t e) :
    t * x.failures ≤ u * x.successes := by
  induction x with
  | stop n => simp [failures, successes]
  | mix l r hl hr =>
    rw [failures, successes, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (hl h.1) (hr h.2)
  | test l r hl hr =>
    obtain ⟨node, left, right⟩ := h
    rw [Nat.mul_add, ← cond, Nat.add_mul] at node
    simp only [failures, successes, Nat.mul_add]
    exact Nat.add_le_add (Nat.le_of_add_le_add_left node)
      (Nat.add_le_add (hl left) (hr right))

/-- The opening retains at least s/d of previous service in expectation.
Each further success uses at least one unit of the remaining rank. -/
theorem price {s q d t u e f y retained : Nat} (x : Tests)
    (marginal : s + q = d) (cond : t + u = e) (h : x.Floor t e)
    (opening : d * f ≤ q * (f + y) + d * x.failures)
    (keep : s * y ≤ d * retained) (rank : x.successes + retained ≤ y) :
    s * t * f ≤ e * q * y := by
  apply matroidPrice marginal cond opening (charge cond x h)
  have room := Nat.mul_le_mul_left d rank
  rw [Nat.mul_add, show d * y = s * y + q * y by rw [← marginal, Nat.add_mul]] at room
  omega

end Tests

/-- At capacity on m independent disjoint routes, write y/n for service,
f/n for failure rate, and c/a for the proposed inverse-rate constant. -/
theorem independentObstruction {s q d m y f n c a : Nat} (mass : 0 < n)
    (capacity : d * y = n * s * m) (premium : q * y ≤ s * f)
    (proposed : a * s * f ≤ c * d * n) :
    a * s * q * m ≤ c * d * d := by
  apply Nat.le_of_mul_le_mul_right _ mass
  calc
    a * s * q * m * n = a * q * (n * s * m) := by ac_rfl
    _ = a * d * (q * y) := by rw [← capacity]; ac_rfl
    _ ≤ a * d * (s * f) := Nat.mul_le_mul_left _ premium
    _ = d * (a * s * f) := by ac_rfl
    _ ≤ d * (c * d * n) := Nat.mul_le_mul_left _ proposed
    _ = c * d * d * n := by ac_rfl

/-- Fair routes at rank 4c + 1 defeat c/a for every positive denominator a.
The constraints admit y = f = m and n = 2. -/
theorem fairCounterexample (c a : Nat) (den : 0 < a) :
    ∃ m : Nat, 0 < m ∧ ∀ n y f : Nat, 0 < n → 2 * y = n * m →
      y ≤ f → ¬ a * f ≤ 2 * c * n := by
  let m := 4 * c + 1
  refine ⟨m, Nat.zero_lt_succ _, ?_⟩
  intro n y f mass capacity premium proposed
  have needed := independentObstruction (d := 2) (s := 1) (q := 1)
    (m := m) (y := y) (f := f) (a := a) (c := c) mass
    (by simpa using capacity) (by simpa using premium)
    (by rw [Nat.mul_one, Nat.mul_comm c 2]; exact proposed)
  have := Nat.le_mul_of_pos_left m den
  simp only [Nat.mul_one] at needed
  omega

/-- In the uniform single-live component, j is the number of labels
before the live one and k is how many the all-dead path tests. -/
def searchCost (d k : Nat) := ((List.range d).map (fun j => min j k)).sum

private theorem searchStep (d k : Nat) :
    searchCost (d + 1) k = searchCost d k + min d k := by
  have append (xs : List Nat) (x : Nat) : (xs ++ [x]).sum = xs.sum + x := by
    induction xs with
    | nil => simp
    | cons a as ih => simp [ih, Nat.add_assoc]
  simp [searchCost, List.range_succ, append]

theorem searchIdentity {d k : Nat} (size : k ≤ d) :
    2 * searchCost d k + k * (k + 1) = 2 * (k * d) := by
  induction size with
  | refl =>
    induction k with
    | zero => rfl
    | succ k ih =>
      have eq : searchCost k (k + 1) = searchCost k k := by
        unfold searchCost
        congr 1
        apply List.map_congr_left
        intro j hj
        have := List.mem_range.mp hj
        omega
      rw [searchStep, eq, Nat.min_eq_left (by omega)]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at ih ⊢
      omega
  | @step d h ih =>
    rw [searchStep, Nat.min_eq_right h, Nat.mul_succ k d]
    omega

theorem searchLower {d k : Nat} (size : k ≤ d) :
    k * (d - 1) ≤ 2 * searchCost d k := by
  have exactCost := searchIdentity size
  have bound := Nat.mul_le_mul_left k size
  rw [Nat.mul_add, Nat.mul_one] at exactCost
  rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- Repeating paths clears the history weights. One unit of probability
is 4 * d * paths.length, of which the single-live component takes a quarter.
The live constraint bounds all other contributions by capacity less
that quarter. The natural subtraction gives the positive part. -/
theorem rankOneCharge {d y cap f : Nat} (paths : List Nat)
    (size : ∀ k ∈ paths, k ≤ d)
    (live : y + d * paths.length ≤ cap + paths.sum)
    (cost : (paths.map (searchCost d)).sum ≤ f) :
    (d - 1) * (y + d * paths.length - cap) ≤ 2 * f := by
  have total (xs : List Nat) (valid : ∀ k ∈ xs, k ≤ d) :
      (d - 1) * xs.sum ≤ 2 * (xs.map (searchCost d)).sum := by
    induction xs with
    | nil => simp
    | cons k ks ih =>
      obtain ⟨head, tail⟩ := List.forall_mem_cons.mp valid
      rw [List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_add,
          Nat.mul_comm (d - 1) k]
      exact Nat.add_le_add (searchLower head) (ih tail)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : y + d * paths.length - cap ≤ paths.sum))
    (Nat.le_trans (total paths size) (Nat.mul_le_mul_left _ cost))

/-- Comparison at every positive floor r ≤ y, after cross multiplication. -/
theorem rankOnePrice {d r y cap f : Nat} (paths : List Nat)
    (size : ∀ k ∈ paths, k ≤ d)
    (live : y + d * paths.length ≤ cap + paths.sum)
    (cost : (paths.map (searchCost d)).sum ≤ f)
    (floor : r ≤ y) (quarter : d * paths.length ≤ cap) :
    (d - 1) * (r + d * paths.length - cap) * y ≤ 2 * f * r := by
  have ratio : (r + d * paths.length - cap) * y ≤ (y + d * paths.length - cap) * r := by
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le quarter
    rw [hw, Nat.add_comm r, Nat.add_comm y, Nat.add_sub_add_left, Nat.add_sub_add_left,
        Nat.sub_mul, Nat.sub_mul, Nat.mul_comm y r]
    have := Nat.mul_le_mul_left w floor
    omega
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right r (rankOneCharge paths size live cost))
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ratio

/-- At capacity the single-live quarter must serve fully. With marginal
one half, the conjectured c/a must then be at least (d - 1)/16. -/
theorem rankOneObstruction {d f c a : Nat} (paths : List Nat)
    (size : ∀ k ∈ paths, k ≤ d) (mass : 0 < d * paths.length)
    (live : d * paths.length ≤ paths.sum)
    (cost : (paths.map (searchCost d)).sum ≤ f)
    (proposed : a * f ≤ 2 * (c * (4 * (d * paths.length)))) :
    a * (d - 1) ≤ 16 * c := by
  have search : (d - 1) * (d * paths.length) ≤ 2 * f := by
    simpa using rankOneCharge (y := d * paths.length) (cap := d * paths.length)
      paths size (by omega) cost
  apply Nat.le_of_mul_le_mul_right _ mass
  calc
    a * (d - 1) * (d * paths.length) = a * ((d - 1) * (d * paths.length)) :=
      Nat.mul_assoc _ _ _
    _ ≤ a * (2 * f) := Nat.mul_le_mul_left _ search
    _ = 2 * (a * f) := by ac_rfl
    _ ≤ 2 * (2 * (c * (4 * (d * paths.length)))) := Nat.mul_le_mul_left _ proposed
    _ = 16 * c * (d * paths.length) := by
      rw [show 16 = 2 * 2 * 4 from rfl]
      ac_rfl

/-- Here p/n is the empty-pair probability. The failure constraint reads
f/n ≥ 1 - p/n + 1/16 + 3/8, expressed without truncated subtraction. -/
theorem correlatedPrice {n p f y : Nat} (empty : 11 * p ≤ 5 * n)
    (cost : 23 * n ≤ 16 * (f + p)) (service : 16 * y = 25 * n) :
    173 * n ≤ 176 * f ∧ 173 * y ≤ 275 * f := by
  omega

namespace Three

private def both (g : Bool → Nat) := g false + g true

/-- Enumerate the eight fresh masks. Each pair has weight nine. -/
def raw (g : Bool → Bool → Bool → Nat) : Nat :=
  both fun a => both fun b => both fun c =>
    (if a.toNat + b.toNat + c.toNat = 2 then 9 else 1) * g a b c

/-- With no residents a live first label ends the search immediately.
Otherwise both labels are tested, in a fixed reveal order. -/
def dead (i : Nat) (a b : Bool) : Nat :=
  if i = 0 ∧ a then 0 else (!a).toNat + (!b).toNat

def row (i j : Nat) := raw fun a b _ => if dead i a b = j then 1 else 0
def capacity := raw fun a b c => (a || b).toNat + c.toNat
def singletonCost := raw fun _ _ c => (!c).toNat

theorem maskTable :
    raw (fun _ _ _ => 1) = 32 ∧ capacity = 50 ∧ singletonCost = 12 ∧
    row 0 0 = 20 ∧ row 0 1 = 10 ∧ row 0 2 = 2 ∧
    row 1 0 = 10 ∧ row 1 1 = 20 ∧ row 1 2 = 2 ∧
    row 2 0 = 10 ∧ row 2 1 = 20 ∧ row 2 2 = 2 := by
  decide

def flow (p v w j : Nat) := p * row 0 j + v * row 1 j + w * row 2 j

/-- The two upper-tail inequalities, the failure lower bound, and
capacity service. The old counts p, v and w represent 0, 1, 2 residents. -/
def Dominates (n p v w f y : Nat) : Prop :=
  p + v + w = n ∧ 32 * p ≤ flow p v w 0 ∧ flow p v w 2 ≤ 32 * w ∧
  32 * (v + 2 * w) + singletonCost * n ≤ 32 * f ∧ 32 * y = capacity * n

/-- The three balance equations and exact counts for the quota policy. -/
def Balanced (n p v w f y : Nat) : Prop :=
  p + v + w = n ∧ 32 * p = flow p v w 0 ∧ 32 * v = flow p v w 1 ∧
  32 * w = flow p v w 2 ∧ 32 * f = 32 * (v + 2 * w) + singletonCost * n ∧
  32 * y = capacity * n

theorem lower {n p v w f y : Nat} (h : Dominates n p v w f y) :
    173 * n ≤ 176 * f ∧ 173 * y ≤ 275 * f := by
  obtain ⟨_, hy, hc, a, _, b, c, _, d, e, _, g⟩ := maskTable
  unfold Dominates flow at h
  rw [a, b, c, d, e, g, hc, hy] at h
  apply correlatedPrice (p := p) <;> omega

theorem balance_iff (n p v w f y : Nat) :
    Balanced n p v w f y ↔
    176 * p = 80 * n ∧ 176 * v = 85 * n ∧ 176 * w = 11 * n ∧
    176 * f = 173 * n ∧ 176 * y = 275 * n := by
  obtain ⟨_, hy, hc, a, b, c, d, e, g, i, j, k⟩ := maskTable
  unfold Balanced flow
  rw [a, b, c, d, e, g, i, j, k, hc, hy]
  constructor <;> intro h <;> omega

/-- The bound for all dominating count laws has a stationary witness
with positive service and equality in the price comparison. -/
theorem endpoint :
    (∀ n p v w f y, Dominates n p v w f y → 173 * y ≤ 275 * f) ∧
    ∃ n p v w f y, 0 < y ∧ Balanced n p v w f y ∧
      Dominates n p v w f y ∧ 275 * f = 173 * y := by
  refine ⟨fun _ _ _ _ _ _ h => (lower h).2, 176, 80, 85, 11, 173, 275,
      by decide, ?_, ?_, by decide⟩
  · rw [balance_iff]
    decide
  · unfold Dominates
    decide

end Three
end Routing.AgePrice

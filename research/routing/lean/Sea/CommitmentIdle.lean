import Sea.Remote

/-!
# Dropped packets versus paid failures under strategic idling

Put nonnegative prices a and b on drops and failed attempts. The first n
opportunities determine drops. Replacing drops by misses with an allowance
of k per world makes the objective additive on this prefix. At each exposed
history the controller can either idle or choose its most likely port.
For capacity one this gives the exact optimum for every pair of prices.
-/
namespace Commitment

open Routing Forecast Remote

variable {s f H : Nat} {xs : List Use} {z : Use}

/-- Minimal cost mass over d hidden transitions when a miss costs a
and an unsuccessful attempt costs an additional b. -/
def price (s f d a b : Nat) : Nat :=
  min (a * (s+f)^d) ((a+b) * wrong s f d)

/-- The costs from different ages are expressed in the same world mass. -/
def budget (s f H a b : Nat) (xs : List Use) : Nat :=
  (xs.map fun x => (s+f)^(H-x.age) * price s f x.age a b).sum

def threshold (s f a b : Nat) : Policy :=
  fun x h => if (a+b) * wrong s f x.age ≤ a * (s+f)^x.age then some h.now else none

private def cost (a b : Nat) (action : Option Bool) (live : Bool) : Nat :=
  a * miss action live + b * failures [play action live]

private theorem cost_active (a b : Nat) (i j : Bool) :
    cost a b (some i) j = (a+b) * miss (some i) j := by
  cases i <;> cases j <;> simp [cost, miss, play, failures]

private theorem cost_idle (a b : Nat) (j : Bool) : cost a b none j = a := by
  simp [cost, miss, play, failures]

private theorem fixed_cost (h : History) (hs : f ≤ s) (d a b : Nat) (action : Option Bool) :
    price s f d a b ≤ tree s f d h (fun k => cost a b action k.now) := by
  cases action with
  | none =>
    simp only [cost_idle, tree_const, Nat.mul_comm ((s+f)^d) a]
    exact Nat.min_le_left _ _
  | some i =>
    simp only [cost_active, tree_scale, fixed_exact s f d hs]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

private theorem fixed_opt (s f : Nat) (h : History) (x : Use) (a b : Nat) :
    tree s f x.age h (fun k => cost a b (threshold s f a b x h) k.now) =
      price s f x.age a b := by
  unfold price threshold
  split
  · rename_i he
    simp only [cost_active, tree_scale, (binary_losses s f x.age h).1, Nat.min_eq_right he]
  · rename_i he
    simp only [cost_idle, tree_const, Nat.min_eq_left (Nat.le_of_not_ge he), Nat.mul_comm ((s+f)^x.age) a]

private def charge (H a b : Nat) (p : Policy) (x : Use) (w : History) : Nat :=
  cost a b (readout H p x w) (current H x w)

private theorem charge_split (s f a b : Nat) (h : History) (x : Use) (hx : Valid H x)
    (p : Policy) :
    tree s f H h (charge H a b p x) =
      (s+f)^(H-x.time) * tree s f (x.time-x.age) h
        (fun u => tree s f x.age u (fun k => cost a b (p x u) k.now)) := by
  let g := fun k => cost a b (p x (rewind x.age k)) k.now
  have marginal := tree_omit s f x.time (H-x.time) h g
  rw [Nat.add_sub_of_le hx.2] at marginal
  have cut := tree_split s f (x.time-x.age) x.age h g
  rw [Nat.sub_add_cancel hx.1] at cut
  have eq : charge H a b p x = fun w => g (rewind (H-x.time) w) := by
    funext w
    simp only [charge, readout, current, rewind_add, g]
  rw [eq, marginal, cut]
  apply congrArg
  apply congrArg
  funext u
  apply tree_congr
  intro k hk
  simp only [g, hk]

private theorem charge_bound (h : History) (hs : f ≤ s) (x : Use) (hx : Valid H x)
    (p : Policy) (a b : Nat) :
    tree s f H h (charge H a b (threshold s f a b) x) =
      (s+f)^(H-x.age) * price s f x.age a b ∧
    (s+f)^(H-x.age) * price s f x.age a b ≤ tree s f H h (charge H a b p x) := by
  have power : H-x.time+(x.time-x.age) = H-x.age := by unfold Valid at hx; omega
  rw [charge_split _ _ _ _ _ _ hx, charge_split _ _ _ _ _ _ hx]
  have scale : (s+f)^(H-x.age) * price s f x.age a b = (s+f)^(H-x.time) *
      tree s f (x.time-x.age) h (fun _ => price s f x.age a b) := by
    rw [tree_const, ← Nat.mul_assoc, ← Nat.pow_add, power]
  rw [scale]
  constructor
  · simp only [fixed_opt]
  · exact Nat.mul_le_mul_left _ (tree_mono _ _ _ _ _ _ fun u => fixed_cost u hs _ _ _ _)

private def payment (H a b : Nat) (xs : List Use) (p : Policy) (w : History) : Nat :=
  a * misses (schedule H xs p w) + b * failures (schedule H xs p w)

private theorem payment_cons (H a b : Nat) (x : Use) (xs : List Use) (p : Policy) (w : History) :
    payment H a b (x::xs) p w = charge H a b p x w + payment H a b xs p w := by
  have hf : failures (schedule H (x::xs) p w) =
      failures [event H p x w] + failures (schedule H xs p w) :=
    failures_append [event H p x w] _
  unfold payment
  rw [hf, miss_cons, Nat.mul_add, Nat.mul_add]
  unfold charge cost loss event
  omega

private theorem payment_bound (h : History) (hs : f ≤ s) (ok : Good H xs)
    (p : Policy) (a b : Nat) :
    tree s f H h (payment H a b xs (threshold s f a b)) = budget s f H a b xs ∧
    budget s f H a b xs ≤ tree s f H h (payment H a b xs p) := by
  induction xs with
  | nil =>
    have eq (u : Policy) : payment H a b [] u = fun _ => 0 := by
      funext w
      simp [payment, schedule, misses, failures]
    simp only [eq, tree_const, Nat.mul_zero, budget, List.map_nil, List.sum_nil]
    exact ⟨True.intro, Nat.le_refl _⟩
  | cons x xs ih =>
    have here := charge_bound h hs x (ok x (List.mem_cons_self ..)) p a b
    have rest := ih (fun y hy => ok y (List.mem_cons_of_mem x hy))
    have step (u : Policy) : tree s f H h (payment H a b (x::xs) u) =
        tree s f H h (charge H a b u x) + tree s f H h (payment H a b xs u) := by
      rw [← tree_add]
      exact congrArg (tree s f H h) (funext (payment_cons H a b x xs u))
    rw [step, step p, here.1, rest.1]
    exact ⟨rfl, Nat.add_le_add here.2 rest.2⟩

/-- The first part gives a policy attaining the minimum price on prefix
misses and failures. The second applies to every history-dependent policy. -/
theorem miss_price (h : History) (hs : f ≤ s) (ok : Good H xs) (p : Policy) (a b : Nat) :
    let ws := worlds s f H h
    let score := fun u => a * total ws (fun w => misses (schedule H xs u w)) +
      b * total ws (fun w => failures (schedule H xs u w))
    score (threshold s f a b) = budget s f H a b xs ∧ budget s f H a b xs ≤ score p := by
  dsimp only
  simp only [← total_scale, ← total_add]
  simp only [total, worlds_tree]
  exact payment_bound h hs ok p a b

/-- Every controller pays at least the displayed budget after allowing
a credit of k drops per world. A failed final attempt is still charged. -/
theorem idle_bound (h : History) (hs : f ≤ s) (ok : Good H xs) (z : Use) (p : Policy)
    (k a b : Nat) :
    let ws := worlds s f H h
    let r := schedule H (xs ++ [z]) p
    budget s f H a b xs ≤ a * (total ws (fun w => drops k (r w)) + (s+f)^H * k) +
      b * total ws (fun w => failures (r w)) := by
  have dm := (drop_bounds (worlds s f H h) (schedule H (xs ++ [z]) p) k xs.length
    (fun _ _ => by simp [schedule_length])).2.1
  rw [admission_window, worlds_length] at dm
  apply Nat.le_trans (miss_price h hs ok p a b).2
  apply Nat.add_le_add (Nat.mul_le_mul_left a dm)
  apply Nat.mul_le_mul_left b
  apply total_mono
  intro w _
  rw [← without_last H xs z p w]
  exact failures_take_le _ _

/-- Use the threshold in the prefix and serve the final queue at drain.
The final decision must be distinguishable from every earlier use. -/
def idleLast (s f a b : Nat) (z : Use) : Policy :=
  fun x h => if x = z then none else threshold s f a b x h

private theorem idle_schedule (s f H a b : Nat) (fresh : z ∉ xs) (w : History) :
    schedule H (xs ++ [z]) (idleLast s f a b z) w =
      schedule H xs (threshold s f a b) w ++ [.idle] := by
  unfold schedule
  rw [List.map_append]
  congr 1
  · apply List.map_congr_left
    intro x hx
    have h : x ≠ z := by rintro rfl; contradiction
    simp only [event, readout, idleLast, if_neg h]
  · simp [event, readout, idleLast, play]

/-- At capacity one, the lower bound is attained simultaneously on the
whole prefix for each pair of prices. The final slot can be left idle. -/
theorem idle_exact (h : History) (hs : f ≤ s) (ok : Good H xs) (fresh : z ∉ xs)
    (a b : Nat) :
    let ws := worlds s f H h
    let r := schedule H (xs ++ [z]) (idleLast s f a b z)
    a * total ws (fun w => drops 0 (r w)) + b * total ws (fun w => failures (r w)) =
      budget s f H a b xs := by
  dsimp only
  simp only [idle_schedule s f H a b fresh, drops_last, Nat.sub_zero, failures_append, failures,
    Nat.add_zero]
  exact (miss_price h hs ok holdLast a b).1

/-- The policy that always waits caps the price at a per prefix slot. -/
theorem budget_cap (s f a b : Nat) (ok : Good H xs) :
    budget s f H a b xs ≤ a * ((s+f)^H * xs.length) := by
  induction xs with
  | nil => simp [budget]
  | cons x xs ih =>
    have v := ok x (List.mem_cons_self ..)
    have le := Nat.le_trans v.1 v.2
    have here : (s+f)^(H-x.age) * price s f x.age a b ≤ a * (s+f)^H := by
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))
      rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.sub_add_cancel le]
      exact Nat.le_refl _
    have rest := ih (fun y hy => ok y (List.mem_cons_of_mem x hy))
    rw [List.length_cons, Nat.mul_succ, Nat.mul_add, Nat.add_comm]
    exact Nat.add_le_add here rest

/-- With strategic waiting the local benchmark may have a strict advantage
in just one coordinate. In either case both pooled ratios are defined. -/
structure OneStrict {W : Type} (ws : List W) (r l : W → List Slot) (k : Nat) : Prop where
  remote_pos : 0 < total ws (fun w => delivered k (r w))
  local_pos : 0 < total ws (fun w => delivered k (l w))
  advantage : total ws (fun w => drops k (l w)) < total ws (fun w => drops k (r w)) ∨
    total ws (fun w => attempts k (l w)) * total ws (fun w => delivered k (r w)) <
    total ws (fun w => attempts k (r w)) * total ws (fun w => delivered k (l w))

/-- Converting a linear bound to a ratio requires accounting for the change
in deliveries. The nonnegative intercept comes from the waiting policy. -/
private theorem cross (a b v N K yl yr dl dr fl fr : Nat)
    (hl : yl + dl = N) (hr : yr + dr = N) (pos : 0 < yr) (cap : v ≤ a * (N + K))
    (left : a * (dl + K) + b * fl < v) (right : v ≤ a * (dr + K) + b * fr) :
    dl < dr ∨ fl * yr < fr * yl := by
  by_cases less : dl < dr
  · exact .inl less
  right
  let c := a * (N + K) - v
  have eqL := congrArg (fun i => a * i) hl
  have eqR := congrArg (fun i => a * i) hr
  simp only [Nat.mul_add] at left right cap eqL eqR
  have remote : a * yr ≤ c + b * fr := by unfold c; rw [Nat.mul_add]; omega
  have localCost : c + b * fl < a * yl := by unfold c; rw [Nat.mul_add]; omega
  have upper := Nat.mul_le_mul_right yl remote
  have lower := Nat.mul_lt_mul_of_pos_right localCost pos
  have intercept := Nat.mul_le_mul_left c (show yl ≤ yr by omega)
  rw [Nat.add_mul, Nat.mul_assoc b, Nat.mul_right_comm a] at upper
  rw [Nat.add_mul, Nat.mul_assoc b] at lower
  apply Nat.lt_of_mul_lt_mul_left (a := b)
  omega

private theorem separate {W : Type} (ws : List W) (r l : W → List Slot)
    (k n a b v : Nat)
    (hr : ∀ w ∈ ws, (r w).length = n + 1)
    (hl : ∀ w ∈ ws, (l w).length = n + 1)
    (cap : v ≤ a * (ws.length * n))
    (right : v ≤ a * (total ws (fun w => drops k (r w)) + ws.length * k) +
      b * total ws (fun w => failures (r w)))
    (margin : a * ((n-k) * total ws (fun w => misses ((l w).take n)) + n * (ws.length * k)) +
      b * (n * total ws (fun w => failures (l w))) < n * v) :
    OneStrict ws r l k := by
  have hne : ws ≠ [] := by
    rintro rfl
    simp only [List.length_nil, Nat.zero_mul, Nat.mul_zero, Nat.le_zero] at cap
    rw [cap, Nat.mul_zero] at margin
    omega
  have pos := pooled_positive ws r k n hr hne
  have left : a * (total ws (fun w => drops k (l w)) + ws.length * k) +
      b * total ws (fun w => failures (l w)) < v := by
    apply Nat.lt_of_mul_lt_mul_left (a := n)
    rw [Nat.mul_add, Nat.mul_left_comm n a, Nat.mul_left_comm n b, Nat.mul_add n]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_left a (Nat.add_le_add_right (drop_bounds ws l k n hl).2.2 _)) _) margin
  have cap' : v ≤ a * (ws.length * (n + 1) + ws.length * k) := by
    rw [Nat.mul_succ]
    exact Nat.le_trans cap (Nat.mul_le_mul_left _ (by omega))
  refine ⟨pos, pooled_positive ws l k n hl hne, ?_⟩
  apply Or.imp (fun h => h) (ratio_iff ws r l k).mpr
  exact cross _ _ _ _ _ _ _ _ _ _ _ (pooled_conservation ws l k n hl)
    (pooled_conservation ws r k n hr) pos cap' left right

/-- A test using only ages, transition weights, prices and capacity.
If it passes, every remote policy loses strictly on at least one metric,
including policies that wait as a function of their entire exposed past. -/
theorem idle_compare {ys : List Use} {u : Use} (h : History) (hs : f ≤ s)
    (ox : Good H xs) (oy : Good H ys) (ou : Valid H u) (same : ys.length = xs.length)
    (z : Use) (k a b : Nat)
    (margin : a * ((xs.length-k) * floor s f H ys + xs.length * ((s+f)^H * k)) +
      b * (xs.length * floor s f H (ys ++ [u])) < xs.length * budget s f H a b xs)
    (p : Policy) :
    OneStrict (worlds s f H h) (schedule H (xs ++ [z]) p)
      (schedule H (ys ++ [u]) holdLast) k := by
  apply separate _ _ _ k xs.length a b (budget s f H a b xs)
    (fun _ _ => by simp [schedule_length]) (fun _ _ => by simp [schedule_length, same])
  · rw [worlds_length]
    exact budget_cap s f a b ox
  · rw [worlds_length]
    exact idle_bound h hs ox z p k a b
  · have el := expected_misses s f h (good_append oy ou)
    rw [← same, admission_window, expected_misses s f h oy, same, worlds_length,
      show holdLast = active (fun _ y => y.now) from rfl, paid,
      ← show holdLast = active (fun _ y => y.now) from rfl, el]
    exact margin

/-- Five offers and a capacity of two. Pricing a drop at 3 and a failed
attempt at 5 separates the policies even with a remote option to wait. -/
theorem delayed_test (h : History) (p : Policy) :
    OneStrict (worlds 3 1 6 h)
      (schedule 6 ([⟨2,2⟩, ⟨3,2⟩, ⟨4,2⟩, ⟨5,2⟩] ++ [⟨6,2⟩]) p)
      (schedule 6 ([⟨2,1⟩, ⟨3,1⟩, ⟨4,1⟩, ⟨5,1⟩] ++ [⟨6,1⟩]) holdLast) 1 := by
  refine idle_compare h ?_ ?_ ?_ ?_ ?_ _ _ 3 5 ?_ p
  all_goals first | decide | simp [Good, Valid]

/-- Four offers with only the initial bit exposed. At prices 2 and 3,
attempt the first two slots and wait in the last two. Totals have mass 256. -/
theorem mixed_test (h : History) :
    let ws := worlds 3 1 4 h
    let r := schedule 4 [⟨1,1⟩, ⟨2,2⟩, ⟨3,3⟩, ⟨4,4⟩] (idleLast 3 1 2 3 ⟨4,4⟩)
    total ws (fun w => drops 0 (r w)) = 416 ∧ total ws (fun w => failures (r w)) = 160 ∧
    total ws (fun w => delivered 0 (r w)) = 608 ∧ total ws (fun w => attempts 0 (r w)) = 768 := by
  intro ws r
  let ys : List Use := [⟨1,1⟩, ⟨2,2⟩]
  let xs : List Use := ys ++ [⟨3,3⟩]
  let z : Use := ⟨4,4⟩
  have shape (w) : r w = schedule 4 ys holdLast w ++ [.idle, .idle] := by rfl
  have hf : total ws (fun w => failures (r w)) = 160 := by
    have eq : (fun w => failures (r w)) = fun w => misses (schedule 4 ys holdLast w) := by
      funext w
      rw [shape, failures_append, show failures [.idle, .idle] = 0 from rfl, Nat.add_zero]
      exact active_misses 4 ys (fun _ u => u.now) w
    rw [eq, expected_misses 3 1 h (by simp [ys, Good, Valid])]
    rfl
  have opt : 2 * total ws (fun w => drops 0 (r w)) + 3 * total ws (fun w => failures (r w)) =
      budget 3 1 4 2 3 xs :=
    idle_exact (xs := xs) (z := z) h (by decide) (by simp [xs, ys, Good, Valid]) (by decide) 2 3
  have fixed : budget 3 1 4 2 3 xs = 1312 := by rfl
  have mass : ws.length = 256 := worlds_length 3 1 4 h
  have balance := pooled_conservation ws r 0 3 (fun _ _ => rfl)
  have work := pooled_accounting ws r 0
  omega

end Commitment

import Std

/-!
# Blind assignments with arbitrary joint outages

A lane is a two-hop relay. The input is a list of assignments, one reliable
first hop per slot. All lanes have their own second-hop opportunity in every
slot. Each nonempty blocked FIFO retries its head and retains it. A working
lane drains immediately. At the end all residents drain successfully, once
per packet. Queue lengths suffice because there is no head-of-line selection.

A posterior is a finite list of worlds with natural weights (clear common
denominators). The blocked mask stays fixed during a burst. A world includes
a live lane that can be reported on revelation. The fast benchmark receives
that report after its first assignment. Under multiple simultaneous outages
this is generally more information than a vector of queue lengths.
-/

namespace Relay.Markets

variable {I : Type} [DecidableEq I]

/-- An explicit finite nonempty enumeration with no repetitions. -/
structure Network (I : Type) [DecidableEq I] where
  lanes : List I
  once : ∀ i, lanes.count i = 1
  seed : I
  K : I → Nat
  positive : ∀ i, 0 < K i

structure World (I : Type) where
  weight : Nat
  blocked : I → Bool
  live : I
  working : blocked live = false

abbrev Trace (I : Type) := World I → List I

structure Counts where
  delivered : Nat
  dropped : Nat
  failed : Nat
  attempts : Nat
  deriving Repr

/-- Execute one lane's projection of the global schedule. The last case
charges the source attempt only to the selected lane. The empty schedule
counts the reliable recovery of the q remaining packets. -/
def run (K : Nat) (blocked : Bool) (i : I) (q : Nat) : List I → Counts
  | [] => ⟨q, 0, 0, q⟩
  | c :: cs =>
    let x := if c = i then 1 else 0
    let admitted := min K (q + x)
    let tx := if 0 < admitted then 1 else 0
    let good := if blocked then 0 else tx
    let bad := if blocked then tx else 0
    let next := run K blocked i (admitted - good) cs
    ⟨good + next.delivered, q + x - K + next.dropped,
     bad + next.failed, x + tx + next.attempts⟩

/-- Duration from the first selection of i to the end, inclusive. -/
def exposure (i : I) : List I → Nat
  | [] => 0
  | c :: cs => if c = i then cs.length + 1 else exposure i cs

theorem live_counts {K : Nat} (hk : 0 < K) (i : I) (cs : List I) :
    run K false i 0 cs = ⟨cs.count i, 0, 0, 2 * cs.count i⟩ := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c = i
    · subst c
      simp [run, Nat.min_eq_right hk, Nat.sub_eq_zero_of_le hk, ih, List.count_cons]
      omega
    · simp [run, h, ih, List.count_cons]

theorem blocked_counts {K : Nat} (hk : 0 < K) (i : I) (cs : List I)
    (q : Nat) (hq : q ≤ K) :
    let s := run K true i q cs
    s.delivered + s.dropped = q + cs.count i ∧
    s.dropped = q + cs.count i - K ∧
    s.failed = (if q = 0 then exposure i cs else cs.length) ∧
    s.attempts = cs.count i + s.delivered + s.failed := by
  induction cs generalizing q with
  | nil => simp [run, exposure]; omega
  | cons c cs ih =>
    let x := if c = i then 1 else 0
    have h := ih (min K (q + x)) (Nat.min_le_left ..)
    simp only [x, run, ↓reduceIte, Nat.sub_zero, Nat.zero_add, List.count_cons,
      beq_iff_eq, exposure, List.length_cons] at h ⊢
    by_cases hc : c = i
    · have hp : 0 < min K (q + 1) := by omega
      simp only [hc, ↓reduceIte, hp, Nat.ne_of_gt hp, ite_self] at h ⊢
      omega
    · by_cases hz : q = 0
      · simp [hc, hz] at h ⊢
        omega
      · simp [hc, hz, Nat.min_eq_right hq, Nat.pos_of_ne_zero hz] at h ⊢
        omega

variable (G : Network I)

def finish (w : World I) (cs : List I) (i : I) : Counts :=
  run (G.K i) (w.blocked i) i 0 cs

theorem lane_counts (w : World I) (cs : List I) (i : I) :
    let s := finish G w cs i
    s.delivered + s.dropped = cs.count i ∧
    s.dropped = (if w.blocked i then cs.count i - G.K i else 0) ∧
    s.failed = (if w.blocked i then exposure i cs else 0) ∧
    s.attempts = cs.count i + s.delivered + s.failed := by
  unfold finish
  cases w.blocked i with
  | false => simp [live_counts (G.positive i)]; omega
  | true =>
    simpa using blocked_counts (G.positive i) i cs 0 (Nat.zero_le _)

/-! ## Finite sums over lanes and over correlated worlds -/

def sumOn {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

section
variable {α : Type} {xs : List α} {f g : α → Nat}

private theorem sum_eq (h : ∀ i, f i = g i) : sumOn xs f = sumOn xs g := by
  rw [funext h]

private theorem sum_le (h : ∀ i, f i ≤ g i) : sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem sum_add (xs : List α) (f g : α → Nat) :
    sumOn xs (fun i => f i + g i) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + g x + sumOn xs _ = f x + sumOn xs _ + (g x + sumOn xs _)
    omega

private theorem factor (xs : List α) (f : α → Nat) (k : Nat) :
    sumOn xs (fun i => k * f i) = k * sumOn xs f := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    change k * f x + sumOn xs _ = k * (f x + sumOn xs _)
    rw [Nat.mul_add, ih]

private theorem factor_right (xs : List α) (f : α → Nat) (k : Nat) :
    sumOn xs (fun i => f i * k) = sumOn xs f * k := by
  simp only [Nat.mul_comm _ k, factor]

private theorem sum_zero (xs : List α) : sumOn xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact (Nat.zero_add _).trans ih

end

private theorem delta (xs : List I) (i : I) (f : I → Nat) :
    sumOn xs (fun j => if i = j then f j else 0) = xs.count i * f i := by
  induction xs with
  | nil => simp [sumOn]
  | cons j xs ih =>
    change (if i = j then f j else 0) + sumOn xs _ = _
    by_cases h : i = j
    · subst i
      rw [ih, List.count_cons]
      simp [Nat.add_mul, Nat.add_comm]
    · rw [ih, List.count_cons]
      simp [h, Ne.symm h]

private theorem at_lane (f : I → Nat) (i : I) : f i ≤ sumOn G.lanes f := by
  have h : sumOn G.lanes (fun j => if i = j then f j else 0) ≤ sumOn G.lanes f := by
    apply sum_le
    intro j
    split <;> omega
  simpa only [delta, G.once, Nat.one_mul] using h

theorem count_total (cs : List I) :
    sumOn G.lanes (fun i => cs.count i) = cs.length := by
  induction cs with
  | nil => exact sum_zero G.lanes
  | cons c cs ih =>
    simp only [List.count_cons, beq_iff_eq, sum_add, ih, List.length_cons]
    rw [delta _ c (fun _ => 1), G.once, Nat.one_mul]

def mass (ws : List (World I)) := sumOn ws World.weight

/-- Unnormalised posterior sum. Multiple worlds may have the same mask. -/
def weighted (ws : List (World I)) (f : World I → Nat) :=
  sumOn ws fun w => w.weight * f w

def risk (ws : List (World I)) (i : I) :=
  weighted ws fun w => if w.blocked i then 1 else 0

def capacity := sumOn G.lanes G.K

def total (ws : List (World I)) (tr : Trace I) (f : Counts → Nat) :=
  weighted ws fun w => sumOn G.lanes fun i => f (finish G w (tr w) i)

variable (ws : List (World I))

section
omit [DecidableEq I]

private theorem weighted_eq {f g : World I → Nat} (h : ∀ w, f w = g w) :
    weighted ws f = weighted ws g := by rw [funext h]

private theorem weighted_le {f g : World I → Nat} (h : ∀ w, f w ≤ g w) :
    weighted ws f ≤ weighted ws g :=
  sum_le fun w => Nat.mul_le_mul_left _ (h w)

private theorem weighted_add (f g : World I → Nat) :
    weighted ws (fun w => f w + g w) = weighted ws f + weighted ws g := by
  simp only [weighted, Nat.mul_add, sum_add]

private theorem weighted_const (c : Nat) :
    weighted ws (fun _ => c) = mass ws * c :=
  factor_right ws World.weight c

private theorem risk_times (i : I) (k : Nat) :
    weighted ws (fun w => if w.blocked i then k else 0) = risk ws i * k := by
  unfold risk weighted
  rw [← factor_right]
  apply sum_eq
  intro w
  cases hw : w.blocked i <;> simp [hw]

private theorem exchange (xs : List I) (f : World I → I → Nat) :
    weighted ws (fun w => sumOn xs (f w)) =
      sumOn xs (fun i => weighted ws fun w => f w i) := by
  induction xs with
  | nil => exact (weighted_const ws 0).trans (Nat.mul_zero _)
  | cons i xs ih =>
    change weighted ws (fun w => f w i + sumOn xs (f w)) = weighted ws _ + sumOn xs _
    rw [weighted_add, ih]

end

/-! ## Least marginal risk and the sharp drop floor -/

private def choose (f : I → Nat) (seed : I) : List I → I
  | [] => seed
  | i :: xs =>
    let j := choose f seed xs
    if f i ≤ f j then i else j

omit [DecidableEq I] in
private theorem choose_min (f : I → Nat) (seed i : I) (xs : List I) (h : i ∈ xs) :
    f (choose f seed xs) ≤ f i := by
  induction xs with
  | nil => simp at h
  | cons j xs ih =>
    rw [choose]
    rcases List.mem_cons.mp h with h | h
    · subst j
      split <;> omega
    · have := ih h
      split <;> omega

def best := choose (risk ws) G.seed G.lanes

theorem least_risk (i : I) : risk ws (best G ws) ≤ risk ws i := by
  apply choose_min
  by_cases h : i ∈ G.lanes
  · exact h
  have hz := List.count_eq_zero_of_not_mem h
  rw [G.once] at hz
  contradiction

/-- There are no independence assumptions in this identity. -/
theorem marginal_drops (cs : List I) :
    total G ws (fun _ => cs) Counts.dropped =
    sumOn G.lanes (fun i => risk ws i * (cs.count i - G.K i)) := by
  unfold total
  rw [exchange]
  apply sum_eq
  intro i
  rw [← risk_times]
  exact weighted_eq ws fun w => (lane_counts G w cs i).2.1

def branch (pre : List I) (post : Trace I) : Trace I := fun w => pre ++ post w

/-- An arbitrary world-dependent tail cannot undo prefix losses. -/
theorem prefix_bound (pre : List I) (post : Trace I) :
    total G ws (fun _ => pre) Counts.dropped ≤
      total G ws (branch pre post) Counts.dropped := by
  apply weighted_le
  intro w
  apply sum_le
  intro i
  rw [(lane_counts G w pre i).2.1, (lane_counts G w _ i).2.1]
  simp only [branch, List.count_append]
  split <;> omega

theorem loss_floor (pre : List I) (post : Trace I) :
    risk ws (best G ws) * (pre.length - capacity G) ≤
      total G ws (branch pre post) Counts.dropped := by
  apply Nat.le_trans _ (prefix_bound G ws pre post)
  rw [marginal_drops]
  have h : pre.length ≤ capacity G + sumOn G.lanes (fun i => pre.count i - G.K i) := by
    rw [← count_total G pre, capacity, ← sum_add]
    exact sum_le fun i => by omega
  have h' : pre.length - capacity G ≤ sumOn G.lanes (fun i => pre.count i - G.K i) := by omega
  apply Nat.le_trans (Nat.mul_le_mul_left (risk ws (best G ws)) h')
  rw [← factor]
  exact sum_le fun i => Nat.mul_le_mul_right _ (least_risk G ws i)

/-- One full allocation of all the buffers. -/
def pack := G.lanes.flatMap fun i => List.replicate (G.K i) i

theorem pack_count (i : I) : (pack G).count i = G.K i := by
  have aux (xs : List I) :
      (xs.flatMap fun j => List.replicate (G.K j) j).count i = xs.count i * G.K i := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      by_cases h : j = i
      · subst j
        simp [List.count_replicate, ih, List.count_cons, Nat.add_mul, Nat.add_comm]
      · simp [h, List.count_replicate, ih, List.count_cons]
  simpa only [G.once, Nat.one_mul] using aux G.lanes

theorem pack_length : (pack G).length = capacity G := by
  rw [← count_total G (pack G)]
  exact sum_eq (pack_count G)

/-- Truncate if the blind horizon is short. Otherwise send the entire
surplus to a least-risk lane. -/
def plan (m : Nat) := (pack G).take m ++ List.replicate (m - capacity G) (best G ws)

theorem plan_length (m : Nat) : (plan G ws m).length = m := by
  simp [plan, pack_length]
  omega

theorem plan_excess (m : Nat) (i : I) :
    (plan G ws m).count i - G.K i =
    if best G ws = i then m - capacity G else 0 := by
  simp only [plan, List.count_append, List.count_replicate, beq_iff_eq]
  by_cases h : capacity G ≤ m
  · rw [List.take_of_length_le (by rw [pack_length]; exact h), pack_count]
    omega
  · have hle := (List.take_sublist m (pack G)).count_le i
    rw [pack_count] at hle
    split <;> omega

def revealed (r : Nat) : Trace I := fun w => List.replicate r w.live

def lengthIs (tr : Trace I) (n : Nat) := ∀ w, (tr w).length = n

omit [DecidableEq I] in
theorem revealed_length (r : Nat) : lengthIs (revealed (I := I) r) r := by
  intro w
  exact List.length_replicate

omit [DecidableEq I] in
theorem branch_length (pre : List I) {post : Trace I} {r : Nat} (hp : lengthIs post r) :
    lengthIs (branch pre post) (pre.length + r) := by
  intro w
  simp [branch, hp w]

theorem reveal_exact (pre : List I) (r : Nat) :
    total G ws (branch pre (revealed r)) Counts.dropped =
    total G ws (fun _ => pre) Counts.dropped := by
  apply weighted_eq
  intro w
  apply sum_eq
  intro i
  rw [(lane_counts G w _ i).2.1, (lane_counts G w pre i).2.1]
  by_cases h : w.live = i
  · subst i
    simp [w.working]
  · simp [branch, revealed, List.count_replicate, h]

/-- This is a legal prefix and suffix for every m and r, even for zero
marginal risk or m = 0. It witnesses equality in loss_floor. -/
theorem floor_attained (m r : Nat) :
    (plan G ws m).length = m ∧ lengthIs (revealed (I := I) r) r ∧
    total G ws (branch (plan G ws m) (revealed r)) Counts.dropped =
      risk ws (best G ws) * (m - capacity G) := by
  refine ⟨plan_length G ws m, revealed_length r, ?_⟩
  rw [reveal_exact, marginal_drops]
  let f := fun i => risk ws i * (m - capacity G)
  calc
    _ = sumOn G.lanes (fun i => if best G ws = i then f i else 0) := by
      apply sum_eq
      intro i
      rw [plan_excess]
      split <;> simp [f]
    _ = _ := by rw [delta, G.once, Nat.one_mul]

/-! ## Attempts and deliveries -/

theorem world_balance (w : World I) (cs : List I) :
    let s := fun f : Counts → Nat => sumOn G.lanes fun i => f (finish G w cs i)
    s Counts.delivered + s Counts.dropped = cs.length ∧
    s Counts.attempts = cs.length + s Counts.delivered + s Counts.failed := by
  dsimp only
  rw [← sum_add, ← count_total G cs]
  constructor
  · exact sum_eq fun i => (lane_counts G w cs i).1
  · rw [← sum_add, ← sum_add]
    exact sum_eq fun i => (lane_counts G w cs i).2.2.2

theorem world_positive (w : World I) {cs : List I} (h : 0 < cs.length) :
    0 < sumOn G.lanes (fun i => (finish G w cs i).delivered) := by
  cases cs with
  | nil => simp at h
  | cons c cs =>
    apply Nat.lt_of_lt_of_le _ (at_lane G _ c)
    obtain ⟨a,b,_⟩ := lane_counts G w (c :: cs) c
    have hk := G.positive c
    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at a b
    split at b <;> omega

theorem weighted_balance {tr : Trace I} {n : Nat} (hlen : lengthIs tr n) :
    let s := total G ws tr
    s Counts.delivered + s Counts.dropped = mass ws * n ∧
    s Counts.attempts = mass ws * n + s Counts.delivered + s Counts.failed := by
  dsimp only [total]
  rw [← weighted_add, ← weighted_const]
  constructor
  · apply weighted_eq
    intro w
    exact (world_balance G w (tr w)).1.trans (hlen w)
  · rw [← weighted_add, ← weighted_add]
    apply weighted_eq
    intro w
    rw [← hlen w]
    exact (world_balance G w (tr w)).2

theorem total_positive {tr : Trace I} {n : Nat} (hlen : lengthIs tr n)
    (hw : 0 < mass ws) (hn : 0 < n) : 0 < total G ws tr Counts.delivered := by
  have h : 0 < weighted ws (fun _ => 1) := by rw [weighted_const, Nat.mul_one]; exact hw
  apply Nat.lt_of_lt_of_le h
  apply weighted_le
  intro w
  exact world_positive G w (by rw [hlen w]; exact hn)

/-- The initially selected lane alone accounts for n failed transmissions
whenever it is blocked. Further blocked lanes can only add to that cost. -/
theorem retry_bound {pre : List I} (hne : 0 < pre.length) {post : Trace I} {n : Nat}
    (hlen : lengthIs (branch pre post) n) :
    risk ws (best G ws) * n ≤ total G ws (branch pre post) Counts.failed := by
  cases pre with
  | nil => simp at hne
  | cons c cs =>
    apply Nat.le_trans (Nat.mul_le_mul_right n (least_risk G ws c))
    rw [← risk_times]
    apply weighted_le
    intro w
    apply Nat.le_trans _ (at_lane G _ c)
    rw [(lane_counts G w _ c).2.2.1, ← hlen w]
    simp [branch, exposure]

/-- Probe a minimum-risk lane and then use a certified live lane. -/
def fresh : Nat → Trace I
  | 0 => fun _ => []
  | r + 1 => branch [best G ws] (revealed r)

theorem fresh_length (n : Nat) : lengthIs (fresh G ws n) n := by
  cases n with
  | zero => exact fun _ => rfl
  | succ r =>
    simpa [fresh, Nat.add_comm] using branch_length [best G ws] (revealed_length r)

private theorem exposure_absent {cs : List I} {i : I} (h : i ∉ cs) :
    exposure i cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    simp [exposure, Ne.symm h.1, ih h.2]

theorem fresh_world (n : Nat) (w : World I) :
    let s := fun f : Counts → Nat => sumOn G.lanes fun i => f (finish G w (fresh G ws n w) i)
    s Counts.dropped = 0 ∧
    s Counts.failed = if w.blocked (best G ws) then n else 0 := by
  dsimp only
  constructor
  · rw [← sum_zero G.lanes]
    apply sum_eq
    intro i
    rw [(lane_counts G w _ i).2.1]
    have hk := G.positive i
    cases n with
    | zero => simp [fresh]
    | succ r =>
      by_cases h : w.live = i
      · subst i
        simp [w.working]
      · simp [fresh, branch, revealed, List.count_cons, List.count_replicate, h]
        split <;> omega
  · let f := fun i => if w.blocked i then n else 0
    have h : sumOn G.lanes (fun i => if best G ws = i then f i else 0) =
        (if w.blocked (best G ws) then n else 0) := by
      rw [delta, G.once, Nat.one_mul]
    rw [← h]
    apply sum_eq
    intro i
    rw [(lane_counts G w _ i).2.2.1]
    cases n with
    | zero => simp [fresh, exposure, f]
    | succ r =>
      by_cases hi : best G ws = i
      · simp [fresh, branch, revealed, exposure, hi, f]
      · by_cases h : w.live = i
        · subst i
          simp [hi, w.working]
        · rw [exposure_absent (by simp [fresh, branch, revealed, Ne.symm hi, Ne.symm h])]
          simp [hi]

theorem fresh_totals (n : Nat) :
    let f := total G ws (fresh G ws n)
    f Counts.dropped = 0 ∧ f Counts.delivered = mass ws * n ∧
    f Counts.failed = risk ws (best G ws) * n ∧
    f Counts.attempts = (2 * mass ws + risk ws (best G ws)) * n := by
  let f := total G ws (fresh G ws n)
  have hd : f Counts.dropped = 0 := by
    rw [← Nat.mul_zero (mass ws), ← weighted_const]
    exact weighted_eq ws fun w => (fresh_world G ws n w).1
  have hf : f Counts.failed = risk ws (best G ws) * n := by
    rw [← risk_times]
    exact weighted_eq ws fun w => (fresh_world G ws n w).2
  obtain ⟨hy,ht⟩ := weighted_balance G ws (fresh_length G ws n)
  unfold f at hd hf
  rw [hd, Nat.add_zero] at hy
  refine ⟨hd, hy, hf, ?_⟩
  rw [ht, hy, hf, Nat.add_mul, Nat.mul_assoc]
  omega

/-- Cross-multiplied pooled ratio, exactly 2 plus minimum marginal risk. -/
theorem fresh_ratio (n : Nat) (hw : 0 < mass ws) (hn : 0 < n) :
    let f := total G ws (fresh G ws n)
    0 < f Counts.delivered ∧
    (2 * mass ws + risk ws (best G ws)) * f Counts.delivered =
      mass ws * f Counts.attempts := by
  obtain ⟨_,hy,_,ht⟩ := fresh_totals G ws n
  dsimp only
  rw [hy, ht]
  exact ⟨Nat.mul_pos hw hn, Nat.mul_left_comm ..⟩

def wins (n : Nat) (tr : Trace I) : Prop :=
  let f := total G ws (fresh G ws n)
  let s := total G ws tr
  0 < f Counts.delivered ∧ 0 < s Counts.delivered ∧
  f Counts.dropped < s Counts.dropped ∧
  f Counts.attempts * s Counts.delivered < f Counts.delivered * s Counts.attempts

private theorem strict_ratio {Y T y t L : Nat} (hy : y < Y)
    (ht : y + L ≤ t) (hT : T = Y + L) (hl : 0 < L) :
    T * y < Y * t := by
  calc
    T * y = Y * y + y * L := by rw [hT, Nat.add_mul, Nat.mul_comm L y]
    _ < Y * y + Y * L := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hy hl) _
    _ = Y * (y + L) := (Nat.mul_add ..).symm
    _ ≤ Y * t := Nat.mul_le_mul_left Y ht

theorem strict_of_drop (hw : 0 < mass ws) {pre : List I} (hne : 0 < pre.length)
    {post : Trace I} {n : Nat} (hlen : lengthIs (branch pre post) n)
    (hn : 0 < n) (hd : 0 < total G ws (branch pre post) Counts.dropped) :
    wins G ws n (branch pre post) := by
  have hf := retry_bound G ws hne hlen
  obtain ⟨hy,ht⟩ := weighted_balance G ws hlen
  obtain ⟨d,y,_,t⟩ := fresh_totals G ws n
  refine ⟨(fresh_ratio G ws n hw hn).1, total_positive G ws hlen hw hn,
    by rw [d]; exact hd, ?_⟩
  rw [y, t]
  have hpos := Nat.mul_pos hw hn
  apply strict_ratio (L := mass ws * n + risk ws (best G ws) * n)
  · omega
  · omega
  · rw [Nat.add_mul, Nat.mul_assoc]
    omega
  · omega

/-- Necessary and sufficient for universal strict improvement on both
metrics. Tail assignments may vary arbitrarily with the world. The
optimal prefix with a revealed continuation witnesses necessity. -/
theorem both_iff (hw : 0 < mass ws) (m r : Nat) :
    (∀ pre : List I, pre.length = m → ∀ post : Trace I, lengthIs post r →
      wins G ws (m + r) (branch pre post)) ↔
    0 < risk ws (best G ws) ∧ capacity G < m := by
  constructor
  · intro h
    obtain ⟨hp,hr,hd⟩ := floor_attained G ws m r
    have hlt := (h (plan G ws m) hp (revealed r) hr).2.2.1
    rw [(fresh_totals G ws (m+r)).1, hd] at hlt
    have hgap := Nat.pos_of_mul_pos_left hlt
    exact ⟨Nat.pos_of_mul_pos_right hlt, by omega⟩
  · rintro ⟨ha,hm⟩ pre hp post hr
    have hlen := branch_length pre hr
    rw [hp] at hlen
    apply strict_of_drop G ws hw (by omega) hlen (by omega)
    exact Nat.lt_of_lt_of_le (Nat.mul_pos ha (by omega)) (loss_floor G ws pre post)

/-! ## A distinct threshold for pooled attempts alone -/

theorem exposure_ge (i : I) (cs : List I) : cs.count i ≤ exposure i cs := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    by_cases h : c = i
    · simpa [List.count_cons, h, exposure] using
        (List.count_le_length (a := i) (l := cs))
    · simpa [List.count_cons, h, exposure] using ih

/-- The first lane c pays the whole retry horizon if blocked. Its excess
assignments are drops. Each assignment to any other blocked lane incurs at
least one retry in its own slot. These charges do not overlap. -/
theorem joint_prefix (c : I) (cs : List I) {post : Trace I} {n : Nat}
    (hlen : lengthIs (branch (c :: cs) post) n) :
    let s := total G ws (branch (c :: cs) post)
    risk ws c * n + risk ws (best G ws) * ((c :: cs).length - G.K c) ≤
      s Counts.dropped + s Counts.failed := by
  let pre := c :: cs
  let tr := branch pre post
  let excess := fun i => pre.count i - (if c = i then G.K i else 0)
  let first := fun i => if c = i then risk ws i * n else 0
  have hc : pre.length ≤ G.K c + sumOn G.lanes excess := by
    have he : sumOn G.lanes (fun i => if c = i then G.K i else 0) = G.K c := by
      rw [delta, G.once, Nat.one_mul]
    rw [← count_total G pre, ← he, ← sum_add]
    apply sum_le
    intro i
    unfold excess
    omega
  have he : pre.length - G.K c ≤ sumOn G.lanes excess := by omega
  have hfirst : sumOn G.lanes first = risk ws c * n := by
    unfold first
    rw [delta _ c (fun i => risk ws i * n), G.once, Nat.one_mul]
  let cost := fun w i => (finish G w (tr w) i).dropped + (finish G w (tr w) i).failed
  have lane (i : I) : first i + risk ws (best G ws) * excess i ≤
      weighted ws (fun w => cost w i) := by
    apply Nat.le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right (excess i) (least_risk G ws i)) (first i))
    by_cases hi : c = i
    · subst i
      simp only [first, ↓reduceIte]
      rw [← Nat.mul_add, ← risk_times]
      apply weighted_le
      intro w
      dsimp only [cost]
      rw [(lane_counts G w _ _).2.1, (lane_counts G w _ _).2.2.1]
      have hl := hlen w
      simp only [tr, pre, branch, excess, List.count_append, List.cons_append, exposure,
        ↓reduceIte, List.length_cons, List.length_append, List.count_cons, beq_self_eq_true] at hl ⊢
      split <;> omega
    · simp only [first, hi, ↓reduceIte, Nat.zero_add, ← risk_times]
      apply weighted_le
      intro w
      dsimp only [cost]
      rw [(lane_counts G w _ _).2.2.1]
      have h := exposure_ge i (tr w)
      unfold tr branch at h
      rw [List.count_append] at h
      simp only [tr, branch, excess, hi, ↓reduceIte, Nat.sub_zero]
      split <;> omega
  have h := sum_le (xs := G.lanes) lane
  rw [sum_add, factor, hfirst, ← exchange] at h
  simp only [cost, sum_add, weighted_add] at h
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _) h

def cheaper (n : Nat) (tr : Trace I) : Prop :=
  let f := total G ws (fresh G ws n)
  let s := total G ws tr
  0 < f Counts.delivered ∧ 0 < s Counts.delivered ∧
  f Counts.attempts * s Counts.delivered < f Counts.delivered * s Counts.attempts

private theorem cheaper_of_gap {tr : Trace I} {n : Nat} (hw : 0 < mass ws) (hn : 0 < n)
    (hl : lengthIs tr n)
    (hgap : risk ws (best G ws) * n <
      total G ws tr Counts.dropped + total G ws tr Counts.failed) :
    cheaper G ws n tr := by
  obtain ⟨hy,ht⟩ := weighted_balance G ws hl
  obtain ⟨_,y,_,t⟩ := fresh_totals G ws n
  refine ⟨(fresh_ratio G ws n hw hn).1, total_positive G ws hl hw hn, ?_⟩
  rw [y, t, Nat.add_mul, Nat.mul_assoc]
  let Y := mass ws * n
  let L := risk ws (best G ws) * n
  let v := total G ws tr Counts.delivered
  have hle : v ≤ Y := by unfold v Y; omega
  have hlt : 2*v + L < total G ws tr Counts.attempts := by unfold v L; omega
  calc
    (2 * Y + L) * v = Y * (2*v) + v*L := by rw [Nat.add_mul]; ac_rfl
    _ ≤ Y * (2*v) + Y*L := Nat.add_le_add_left (Nat.mul_le_mul_right L hle) _
    _ = Y * (2*v + L) := (Nat.mul_add ..).symm
    _ < _ := Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos hw hn)

/-- Sending the entire prefix to one lane has a closed-form cost, also
when the report precedes the first assignment. -/
theorem pinned_totals (i : I) (m r : Nat) :
    let s := total G ws (branch (List.replicate m i) (revealed r))
    s Counts.dropped = risk ws i * (m - G.K i) ∧
    s Counts.failed = risk ws i * (if m = 0 then 0 else m+r) := by
  dsimp only
  constructor
  · rw [reveal_exact, marginal_drops]
    let f := fun j => risk ws j * (m - G.K j)
    calc
      _ = sumOn G.lanes (fun j => if i = j then f j else 0) := by
        apply sum_eq
        intro j
        by_cases h : i = j <;> simp [List.count_replicate, h, f]
      _ = _ := by rw [delta, G.once, Nat.one_mul]
  · rw [← risk_times]
    apply weighted_eq
    intro w
    let f := fun j => if w.blocked j then (if m = 0 then 0 else m+r) else 0
    calc
      _ = sumOn G.lanes (fun j => if i = j then f j else 0) := by
        apply sum_eq
        intro j
        rw [(lane_counts G w _ j).2.2.1]
        by_cases h : w.live = j
        · subst j
          simp [w.working, f]
        · by_cases hij : i = j
          · subst j
            cases m with
            | zero =>
              rw [exposure_absent (by simp [branch, revealed, Ne.symm h])]
              simp [f]
            | succ k =>
              simp [branch, revealed, List.replicate_succ, exposure, f]
              split <;> omega
          · rw [exposure_absent (by simp [branch, revealed, Ne.symm h, Ne.symm hij])]
            simp [hij]
      _ = _ := by rw [delta, G.once, Nat.one_mul]

private theorem no_gap (i : I) (m r : Nat)
    (hmin : risk ws i = risk ws (best G ws)) (h : risk ws i = 0 ∨ m ≤ G.K i) :
    ¬ cheaper G ws (m + r) (branch (List.replicate m i) (revealed r)) := by
  let tr := branch (List.replicate m i) (revealed r)
  have hl : lengthIs tr (m + r) := by
    simpa using branch_length (List.replicate m i) (revealed_length r)
  obtain ⟨hy,ht⟩ := weighted_balance G ws hl
  obtain ⟨d,f⟩ := pinned_totals G ws i m r
  have hz : total G ws tr Counts.dropped = 0 := by
    unfold tr
    rw [d]
    rcases h with h | h
    · rw [h, Nat.zero_mul]
    · rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero]
  have hle : total G ws tr Counts.failed ≤ risk ws (best G ws) * (m+r) := by
    unfold tr
    rw [f,hmin]
    exact Nat.mul_le_mul_left _ (by split <;> omega)
  rw [hz, Nat.add_zero] at hy
  obtain ⟨_,y,_,t⟩ := fresh_totals G ws (m+r)
  have hc : total G ws tr Counts.attempts ≤ (2 * mass ws + risk ws (best G ws)) * (m+r) := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  intro contra
  have hlt := contra.2.2
  unfold tr at hy hc
  rw [t,y,hy,Nat.mul_comm _ (mass ws * (m+r))] at hlt
  exact Nat.not_le_of_gt hlt (Nat.mul_le_mul_left _ hc)

/-- Universal strict improvement in pooled attempts alone begins precisely
when the blind length exceeds the *largest* capacity among all minimizers.
The right side is written without an auxiliary maximum operator. -/
theorem pooled_iff (hw : 0 < mass ws) (m r : Nat) :
    (∀ pre : List I, pre.length = m → ∀ post : Trace I, lengthIs post r →
      cheaper G ws (m + r) (branch pre post)) ↔
    0 < risk ws (best G ws) ∧
      ∀ i, risk ws i = risk ws (best G ws) → G.K i < m := by
  constructor
  · intro h
    have hpin (i : I) := h (List.replicate m i) List.length_replicate
      (revealed r) (revealed_length r)
    constructor
    · apply Nat.pos_of_ne_zero
      intro hz
      exact no_gap G ws _ m r rfl (Or.inl hz) (hpin _)
    · intro i hi
      apply Nat.lt_of_not_ge
      intro hle
      exact no_gap G ws i m r hi (Or.inr hle) (hpin i)
  · rintro ⟨ha,hk⟩ pre hp post hr
    have hm := hk (best G ws) rfl
    have hn : 0 < m+r := by omega
    have hl := branch_length pre hr
    rw [hp] at hl
    apply cheaper_of_gap G ws hw hn hl
    cases pre with
    | nil => simp at hp; omega
    | cons c cs =>
      apply Nat.lt_of_lt_of_le _ (joint_prefix G ws c cs hl)
      have hmin := least_risk G ws c
      by_cases he : risk ws c = risk ws (best G ws)
      · have hcap := hk c he
        rw [he]
        exact Nat.lt_add_of_pos_right (Nat.mul_pos ha (by omega))
      · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) hn)
          (Nat.le_add_right _ _)

/-! ## When a one-bit observation suffices -/

/-- Only the success/failure bit of the first relay attempt is used.
Recovery makes no failed attempts, so the single-slot count is observable
before recovery. Stay after success and use the backup after failure. -/
def afterProbe (first backup : I) (w : World I) :=
  if (finish G w [first] first).failed = 0 then first else backup

theorem probe_bit (first backup : I) (w : World I) :
    afterProbe G first backup w = if w.blocked first then backup else first := by
  unfold afterProbe
  rw [(lane_counts G w _ _).2.2.1]
  cases h : w.blocked first <;> simp [exposure]

def oneBit (backup : I) : Nat → Trace I
  | 0 => fun _ => []
  | r + 1 => fun w => best G ws :: List.replicate r (afterProbe G (best G ws) backup w)

theorem one_bit_length (backup : I) (n : Nat) : lengthIs (oneBit G ws backup n) n := by
  intro w
  cases n <;> simp [oneBit]

omit [DecidableEq I] in
private theorem weighted_support {f g : World I → Nat}
    (h : ∀ w ∈ ws, 0 < w.weight → f w = g w) : weighted ws f = weighted ws g := by
  unfold weighted sumOn
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  by_cases hz : w.weight = 0
  · simp [hz]
  · rw [h w hw (Nat.pos_of_ne_zero hz)]

/-- The backup need only be live in positive-weight worlds where the first
lane fails. In particular, a distinct backup suffices with at most one
blocked lane. No information about unchosen queues is required. -/
theorem one_bit_totals (backup : I)
    (safe : ∀ w ∈ ws, 0 < w.weight → w.blocked (best G ws) = true →
      w.blocked backup = false) (n : Nat) :
    let s := total G ws (oneBit G ws backup n)
    s Counts.dropped = 0 ∧ s Counts.delivered = mass ws * n ∧
    s Counts.failed = risk ws (best G ws) * n ∧
    s Counts.attempts = (2 * mass ws + risk ws (best G ws)) * n := by
  have same (w : World I) (hw : w ∈ ws) (hp : 0 < w.weight) :
      let s := fun f : Counts → Nat =>
        sumOn G.lanes fun i => f (finish G w (oneBit G ws backup n w) i)
      s Counts.dropped = 0 ∧
      s Counts.failed = if w.blocked (best G ws) then n else 0 := by
    have h : w.blocked (afterProbe G (best G ws) backup w) = false := by
      rw [probe_bit]
      split
      · exact safe w hw hp ‹_›
      · exact Bool.eq_false_iff.mpr ‹_›
    let v : World I := { w with live := afterProbe G (best G ws) backup w, working := h }
    cases n with
    | zero => exact fresh_world G ws 0 v
    | succ r => exact fresh_world G ws (r+1) v
  have hd : total G ws (oneBit G ws backup n) Counts.dropped = 0 := by
    rw [← Nat.mul_zero (mass ws), ← weighted_const]
    exact weighted_support ws fun w hw hp => (same w hw hp).1
  have hf : total G ws (oneBit G ws backup n) Counts.failed = risk ws (best G ws) * n := by
    rw [← risk_times]
    exact weighted_support ws fun w hw hp => (same w hw hp).2
  obtain ⟨hy,ht⟩ := weighted_balance G ws (one_bit_length G ws backup n)
  rw [hd, Nat.add_zero] at hy
  refine ⟨hd, hy, hf, ?_⟩
  rw [ht, hy, hf, Nat.add_mul, Nat.mul_assoc]
  omega

/-! ## Three relays, two simultaneous outages

The only live relay is 0, 1 or 2 with respective weights 1, 3 and 2.
The capacities are 1, 2 and 3. Lane 1 minimizes risk at 3/6. -/

namespace Three

def network : Network (Fin 3) where
  lanes := [0,1,2]
  once := by decide
  seed := 2
  K := fun i => i.val + 1
  positive := by decide

def posterior : List (World (Fin 3)) := [
  ⟨1, fun i => i != 0, 0, rfl⟩,
  ⟨3, fun i => i != 1, 1, rfl⟩,
  ⟨2, fun i => i != 2, 2, rfl⟩]

theorem thresholds (m r : Nat) :
    ((∀ pre : List (Fin 3), pre.length = m → ∀ post : Trace (Fin 3), lengthIs post r →
      cheaper network posterior (m + r) (branch pre post)) ↔ 2 < m) ∧
    ((∀ pre : List (Fin 3), pre.length = m → ∀ post : Trace (Fin 3), lengthIs post r →
      wins network posterior (m + r) (branch pre post)) ↔ 6 < m) := by
  have hw : 0 < mass posterior := by decide
  have hmin : risk posterior (best network posterior) = 3 := by decide
  have hcap : capacity network = 6 := by decide
  have hbest : ∀ i, risk posterior i = 3 ↔ i = 1 := by decide
  rw [pooled_iff network posterior hw, both_iff network posterior hw, hmin, hcap]
  simp [hbest, network]

/-- With eight blind assignments, two revealed assignments and mass six,
the sharp drop total is six. The fresh benchmark delivers all ten per
world at a pooled cost of 150/60 = 5/2. -/
theorem concrete_totals :
    total network posterior (branch (plan network posterior 8) (revealed 2)) Counts.dropped = 6 ∧
    total network posterior (fresh network posterior 10) Counts.delivered = 60 ∧
    total network posterior (fresh network posterior 10) Counts.attempts = 150 := by
  decide

/-- No fixed backup in the one-bit policy reproduces the live report
here. At horizon three the report policy has no drops and nine weighted
failures. Every fixed backup incurs a drop or incurs more failures. -/
theorem one_bit_gap :
    total network posterior (fresh network posterior 3) Counts.dropped = 0 ∧
    total network posterior (fresh network posterior 3) Counts.failed = 9 ∧
    ∀ j : Fin 3, 0 < total network posterior (oneBit network posterior j 3) Counts.dropped ∨
      9 < total network posterior (oneBit network posterior j 3) Counts.failed := by
  decide

end Three
end Relay.Markets

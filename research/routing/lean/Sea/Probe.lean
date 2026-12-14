import Sea.Markets

/-!
# Exactly how many delayed exit observations suffice?

In the static-outage model of Markets, commit M = total capacity
assignments without feedback. Before one final assignment the sender
gets the recorded exit bits of the first b selections, in order.
No live-lane identity is revealed. A word of tests and one fallback
represent a set of at most b + 1 lanes, allowing repetitions.
All losses below are unnormalised weighted totals.
-/

namespace Relay.Markets.Probe

variable {I : Type} [DecidableEq I] (G : Network I) (ws : List (World I))

/-- A local monitor records whether this lane has seen zero exit failures
through the selected slot. Final recovery adds no failures. -/
def record (w : World I) (past : List I) (i : I) : Bool :=
  decide ((finish G w (past ++ [i]) i).failed = 0)

/-- A selected lane certainly attempts its exit in this slot. In this
static model the bit therefore gives the status of that lane. -/
theorem record_eq (w : World I) (past : List I) (i : I) :
    record G w past i = !w.blocked i := by
  have h := exposure_ge i (past ++ [i])
  simp [List.count_append] at h
  unfold record
  rw [(lane_counts G w _ i).2.2.1]
  cases w.blocked i <;> simp
  omega

private theorem exposure_increment (i : I) (past : List I) :
    exposure i (past ++ [i]) = exposure i past + 1 := by
  induction past with
  | nil => simp [exposure]
  | cons j js ih =>
    by_cases h : j = i <;> simp [exposure, h, ih]

/-- An equivalent measurement uses the exit ACK of the current slot.
The counter increments once if the attempted exit is blocked. -/
theorem exit_ack (w : World I) (past : List I) (i : I) :
    record G w past i = decide ((finish G w (past ++ [i]) i).failed =
      (finish G w past i).failed) := by
  rw [record_eq, (lane_counts G w _ i).2.2.1, (lane_counts G w _ i).2.2.1,
    exposure_increment]
  cases w.blocked i <;> simp

/-- The occupancy update of Markets.run, stopped before final recovery. -/
def queue (w : World I) (cs : List I) (i : I) : Nat :=
  cs.foldl (fun q c =>
    let admitted := min (G.K i) (q + if c = i then 1 else 0)
    let tx := if 0 < admitted then 1 else 0
    admitted - (if w.blocked i then 0 else tx)) 0

theorem queue_count (w : World I) (cs : List I) (i : I) :
    queue G w cs i = if w.blocked i then min (G.K i) (cs.count i) else 0 := by
  have aux (xs : List I) :
      queue G w xs.reverse i =
        if w.blocked i then min (G.K i) (xs.reverse.count i) else 0 := by
    induction xs with
    | nil => simp [queue]
    | cons j js ih =>
      rw [List.reverse_cons, queue, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ← queue, ih, List.count_append]
      cases w.blocked i <;> by_cases h : j = i <;>
        simp [h, List.count_cons, Nat.min_eq_right (G.positive i)] <;> omega
  simpa only [List.reverse_reverse] using aux cs.reverse

/-- The selected relay being empty immediately after service is a third
equivalent bit. An always-successful first-hop ACK is not such a bit. -/
theorem queue_bit (w : World I) (past : List I) (i : I) :
    record G w past i = decide (queue G w (past ++ [i]) i = 0) := by
  rw [record_eq, queue_count, List.count_append]
  have hk := G.positive i
  cases w.blocked i <;> simp
  omega

def reports (w : World I) (past : List I) : List I → List Bool
  | [] => []
  | i :: is => record G w past i :: reports w (past ++ [i]) is

theorem reports_eq (w : World I) (past tests : List I) :
    reports G w past tests = tests.map (fun i => !w.blocked i) := by
  induction tests generalizing past with
  | nil => rfl
  | cons i is ih => rw [reports, List.map_cons, record_eq, ih]

/-- The callback is chosen with knowledge of the fixed prefix but only
sees its delivered report vector at run time. -/
def play (b : Nat) (pre : List I) (act : List Bool → I) : Trace I :=
  branch pre (fun w => [act (reports G w [] (pre.take b))])

def loss (b : Nat) (pre : List I) (act : List Bool → I) :=
  total G ws (play G b pre act) Counts.dropped

def joint (j : I) (tests : List I) :=
  weighted ws fun w => if (j :: tests).all w.blocked then 1 else 0

private theorem listed (i : I) : i ∈ G.lanes :=
  List.count_pos_iff.mp (by rw [G.once]; decide)

private theorem lane_le (i : I) (f : I → Nat) :
    f i ≤ sumOn G.lanes f := by
  have aux (xs : List I) (h : i ∈ xs) : f i ≤ sumOn xs f := by
    induction xs with
    | nil => simp at h
    | cons j ys ih =>
      change f i ≤ f j + sumOn ys f
      rcases List.mem_cons.mp h with rfl | hy
      · omega
      · exact Nat.le_trans (ih hy) (Nat.le_add_left ..)
  exact aux _ (listed G i)

omit [DecidableEq I] in
private theorem weight_mono {f g : World I → Nat} (h : ∀ w, f w ≤ g w) :
    weighted ws f ≤ weighted ws g := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih => exact Nat.add_le_add (Nat.mul_le_mul_left _ (h w)) ih

omit [DecidableEq I] in
private theorem equal_of_sum {f g : I → Nat} (hle : ∀ i, f i ≤ g i)
    (xs : List I) (he : sumOn xs f = sumOn xs g) (i : I) (hi : i ∈ xs) :
    f i = g i := by
  have mono (ys : List I) : sumOn ys f ≤ sumOn ys g := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons j js ih => exact Nat.add_le_add (hle j) ih
  induction xs with
  | nil => simp at hi
  | cons j js ih =>
    change f j + sumOn js f = g j + sumOn js g at he
    have := mono js
    have := hle j
    rcases List.mem_cons.mp hi with rfl | hm
    · omega
    · exact ih (by omega) hm

private theorem balanced {pre : List I} (hp : pre.length = capacity G)
    (hle : ∀ i, pre.count i ≤ G.K i) (i : I) : pre.count i = G.K i :=
  equal_of_sum hle G.lanes ((count_total G pre).trans hp) i (listed G i)

/-- After exactly filling the assignment quotas, the last choice drops
one packet precisely in the worlds where its exit is blocked. -/
theorem last_drop {pre : List I} (hfill : ∀ i, pre.count i = G.K i)
    (w : World I) (j : I) :
    sumOn G.lanes (fun i => (finish G w (pre ++ [j]) i).dropped) =
      if w.blocked j then 1 else 0 := by
  have aux (xs : List I) :
      sumOn xs (fun i => (finish G w (pre ++ [j]) i).dropped) =
        if w.blocked j then xs.count j else 0 := by
    induction xs with
    | nil => simp [sumOn]
    | cons i xs ih =>
      change (finish G w (pre ++ [j]) i).dropped + sumOn xs _ = _
      rw [ih, (lane_counts G w _ i).2.1, List.count_append, hfill]
      by_cases h : j = i
      · subst i
        simp [List.count_cons]
        split <;> omega
      · simp [List.count_cons, h, Ne.symm h]
  rw [aux, G.once]

/-- Each policy pays at least the joint failure mass of some nonempty
set of at most b+1 lanes. Overfilling a lane already gives a singleton.
Otherwise the all-failure report fixes the backup. -/
theorem lower (b : Nat) (pre : List I) (hp : pre.length = capacity G)
    (act : List Bool → I) :
    ∃ (j : I) (tests : List I), tests.length ≤ b ∧
      joint ws j tests ≤ loss G ws b pre act := by
  by_cases hov : ∃ i, G.K i < pre.count i
  · obtain ⟨i, hi⟩ := hov
    refine ⟨i, [], Nat.zero_le _, ?_⟩
    unfold joint loss total
    apply weight_mono
    intro w
    apply Nat.le_trans _ (lane_le G i _)
    rw [(lane_counts G w _ i).2.1]
    simp only [play, branch, List.count_append, List.all_cons, List.all_nil, Bool.and_true]
    split <;> omega
  · have hfill := balanced G hp (fun i => Nat.le_of_not_lt fun h => hov ⟨i,h⟩)
    let t := pre.take b
    let j := act (List.replicate t.length false)
    refine ⟨j, t, List.length_take_le .., ?_⟩
    unfold joint loss total play branch
    apply weight_mono
    intro w
    rw [last_drop G hfill, reports_eq]
    split
    next h =>
      have hall := List.all_eq_true.mp h
      have hj := hall j (by simp)
      have hm : t.map (fun i => !w.blocked i) = List.replicate t.length false := by
        apply List.map_eq_replicate_iff.mpr
        intro i hi
        simp [hall i (by simp [hi])]
      rw [hm, if_pos hj]
      exact Nat.le_refl _
    next => exact Nat.zero_le _

/-- Move one copy of each requested lane to the front, preserving every
count. Repeated requests can reuse a single observation. -/
private theorem reorder (tests stock : List I) (h : tests ⊆ stock) :
    ∃ pre : List I, (∀ i, pre.count i = stock.count i) ∧
      tests ⊆ pre.take tests.length := by
  induction tests generalizing stock with
  | nil => exact ⟨stock, fun _ => rfl, by simp⟩
  | cons j js ih =>
    have hj := h (List.mem_cons_self ..)
    by_cases hr : j ∈ js
    · obtain ⟨pre, hc, ht⟩ := ih stock (fun _ hi => h (List.mem_cons_of_mem _ hi))
      refine ⟨pre, hc, ?_⟩
      intro i hi
      apply (List.take_sublist_take_left (Nat.le_succ js.length)).subset
      apply ht
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hr
      · exact hi
    · have hs : js ⊆ stock.erase j := by
        intro i hi
        have hn : i ≠ j := fun he => hr (he ▸ hi)
        exact (List.mem_erase_of_ne hn).mpr (h (List.mem_cons_of_mem _ hi))
      obtain ⟨pre, hc, ht⟩ := ih (stock.erase j) hs
      refine ⟨j :: pre, ?_, ?_⟩
      · intro i
        rw [List.count_cons, hc, List.count_erase]
        by_cases hi : j = i
        · subst i
          have := List.count_pos_iff.mpr hj
          simp
          omega
        · simp [hi]
      · rw [List.length_cons, List.take_succ_cons]
        intro i hi
        exact List.mem_cons.mpr ((List.mem_cons.mp hi).imp_right fun hmem => ht hmem)

/-- Use the first observed working lane, with j as the default. -/
def select (j : I) : List I → List Bool → I
  | i :: _, true :: _ => i
  | _ :: is, false :: bs => select j is bs
  | _, _ => j

omit [DecidableEq I] in
private theorem select_eq (j : I) (tests : List I) (w : World I) :
    w.blocked (select j tests (tests.map (fun i => !w.blocked i))) =
      (j :: tests).all w.blocked := by
  induction tests with
  | nil => simp [select]
  | cons i is ih =>
    cases h : w.blocked i <;> simp [select, h, ih]

/-- Any proposed set of tests and backup can be matched or improved by
an admissible policy. The extra observed slots may supply more evidence. -/
theorem upper (b : Nat) (j : I) (tests : List I) (ht : tests.length ≤ b) :
    ∃ (pre : List I) (act : List Bool → I), pre.length = capacity G ∧
      loss G ws b pre act ≤ joint ws j tests := by
  have hs : tests ⊆ pack G := by
    intro i _
    exact List.count_pos_iff.mp (by rw [pack_count]; exact G.positive _)
  obtain ⟨pre, hc, hm⟩ := reorder tests (pack G) hs
  have hfill (i : I) := (hc i).trans (pack_count G i)
  have hp : pre.length = capacity G := by
    rw [← count_total G pre, funext hfill]
    rfl
  have ht' : tests ⊆ pre.take b :=
    fun _ hi => (List.take_sublist_take_left ht).subset (hm hi)
  refine ⟨pre, select j (pre.take b), hp, ?_⟩
  unfold joint loss total play branch
  apply weight_mono
  intro w
  rw [last_drop G hfill, reports_eq, select_eq]
  split
  next hall =>
    have h : (j :: tests).all w.blocked = true := by
      apply List.all_eq_true.mpr
      intro i hi
      apply List.all_eq_true.mp hall
      exact List.mem_cons.mpr ((List.mem_cons.mp hi).imp_right fun hmem => ht' hmem)
    rw [if_pos h]
    exact Nat.le_refl _
  next => exact Nat.zero_le _

/-- A minimum includes a policy attaining it. -/
def Minimum (b n : Nat) : Prop :=
  (∀ pre : List I, pre.length = capacity G → ∀ act : List Bool → I,
    n ≤ loss G ws b pre act) ∧
  ∃ (pre : List I) (act : List Bool → I), pre.length = capacity G ∧
    loss G ws b pre act = n

/-- The optimal weighted loss is exactly the minimum joint failure mass
of one to b+1 lanes. A repeated lane does not change a conjunction. -/
theorem minimum_iff (b n : Nat) :
    Minimum G ws b n ↔
      (∀ (j : I) (tests : List I), tests.length ≤ b → n ≤ joint ws j tests) ∧
      ∃ (j : I) (tests : List I), tests.length ≤ b ∧ joint ws j tests = n := by
  have lo (hp : ∀ pre : List I, pre.length = capacity G → ∀ act : List Bool → I,
      n ≤ loss G ws b pre act) (j : I) (tests : List I) (ht : tests.length ≤ b) :
      n ≤ joint ws j tests := by
    obtain ⟨pre, act, hl, h⟩ := upper G ws b j tests ht
    exact Nat.le_trans (hp pre hl act) h
  have hi (ht : ∀ (j : I) (tests : List I), tests.length ≤ b → n ≤ joint ws j tests)
      (pre : List I) (hl : pre.length = capacity G) (act : List Bool → I) :
      n ≤ loss G ws b pre act := by
    obtain ⟨j, tests, hb, h⟩ := lower G ws b pre hl act
    exact Nat.le_trans (ht j tests hb) h
  constructor
  · rintro ⟨hp, pre, act, hl, he⟩
    obtain ⟨j, tests, hb, h⟩ := lower G ws b pre hl act
    exact ⟨lo hp, j, tests, hb, Nat.le_antisymm (he ▸ h) (lo hp j tests hb)⟩
  · rintro ⟨ht, j, tests, hb, he⟩
    obtain ⟨pre, act, hl, h⟩ := upper G ws b j tests hb
    exact ⟨hi ht, pre, act, hl, Nat.le_antisymm (he ▸ h) (hi ht pre hl act)⟩

theorem attained (b : Nat) : ∃ n, Minimum G ws b n := by
  have aux (n : Nat) (hn : ∃ (j : I) (t : List I), t.length ≤ b ∧ joint ws j t = n) :
      ∃ m, Minimum G ws b m := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : ∃ (j : I) (t : List I), t.length ≤ b ∧ joint ws j t < n
      · obtain ⟨j, t, hb, hlt⟩ := h
        exact ih _ hlt ⟨j, t, hb, rfl⟩
      · exact ⟨n, (minimum_iff G ws b n).mpr
          ⟨fun j t ht => Nat.le_of_not_lt fun hlt => h ⟨j, t, ht, hlt⟩, hn⟩⟩
  exact aux _ ⟨G.seed, [], Nat.zero_le _, rfl⟩

/-- A finite private seed sampled independently of the outage cannot
improve the minimum, even when it changes both prefix and callback. -/
theorem lottery_bound {b n : Nat} (hm : Minimum G ws b n) {S : Type}
    (seeds : List S) (weight : S → Nat) (pre : S → List I)
    (act : S → List Bool → I) (hp : ∀ s, (pre s).length = capacity G) :
    sumOn seeds weight * n ≤
      sumOn seeds (fun s => weight s * loss G ws b (pre s) (act s)) := by
  induction seeds with
  | nil => simp [sumOn]
  | cons s ss ih =>
    change (weight s + sumOn ss weight) * n ≤
      weight s * loss G ws b (pre s) (act s) + sumOn ss _
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hm.1 _ (hp s) (act s))) ih

/-- At most b+1 lanes meet every positive-weight live set. -/
def Cover (b : Nat) : Prop :=
  ∃ (j : I) (tests : List I), tests.length ≤ b ∧
    ∀ w ∈ ws, 0 < w.weight → ∃ i ∈ j :: tests, w.blocked i = false

omit [DecidableEq I] in
private theorem joint_zero (j : I) (tests : List I) :
    joint ws j tests = 0 ↔
      ∀ w ∈ ws, 0 < w.weight → ∃ i ∈ j :: tests, w.blocked i = false := by
  induction ws with
  | nil => simp [joint, weighted, sumOn]
  | cons w ws ih =>
    change w.weight * (if (j :: tests).all w.blocked then 1 else 0) +
      joint ws j tests = 0 ↔ _
    rw [Nat.add_eq_zero_iff, ih, List.forall_mem_cons]
    apply and_congr_left'
    have he : (j :: tests).all w.blocked = false ↔
        ∃ i ∈ j :: tests, w.blocked i = false := by
      simp only [List.all_eq_false, Bool.not_eq_true]
    rw [← he]
    cases (j :: tests).all w.blocked <;> simp

theorem zero_iff (b : Nat) : Minimum G ws b 0 ↔ Cover ws b := by
  rw [minimum_iff]
  simp only [Nat.zero_le, implies_true, true_and, joint_zero, Cover]

/-- Fresh uses a least-risk first choice and is told a live lane for the
rest. It strictly wins on both metrics against every delayed controller
exactly when no such cover exists. -/
theorem both_iff (hw : 0 < mass ws) (b : Nat) :
    (∀ pre : List I, pre.length = capacity G → ∀ act : List Bool → I,
      wins G ws (capacity G + 1) (play G b pre act)) ↔ ¬ Cover ws b := by
  rw [← zero_iff G ws]
  constructor
  · intro h hz
    obtain ⟨pre, act, hp, hd⟩ := hz.2
    have hh := (h pre hp act).2.2.1
    rw [(fresh_totals G ws _).1] at hh
    exact Nat.ne_of_gt hh hd
  · intro h pre hp act
    have hd : 0 < loss G ws b pre act := Nat.pos_of_ne_zero fun hz =>
      h ⟨fun _ _ _ => Nat.zero_le _, pre, act, hp, hz⟩
    have hn : 0 < pre.length := by
      rw [hp]
      exact Nat.lt_of_lt_of_le (G.positive G.seed) (lane_le G G.seed G.K)
    have hl : lengthIs (play G b pre act) (capacity G + 1) := by
      intro w
      simp [play, branch, hp]
    exact strict_of_drop G ws hw hn hl (Nat.succ_pos _) hd

/-- All assignments after the b recorded ones remain unobserved. Thus
the result only depends on the number of available reports. -/
theorem more_reports {b c n m : Nat} (hbc : b ≤ c)
    (hb : Minimum G ws b n) (hc : Minimum G ws c m) : m ≤ n := by
  obtain ⟨j, t, hl, rfl⟩ := ((minimum_iff G ws _ _).mp hb).2
  exact ((minimum_iff G ws _ _).mp hc).1 j t (Nat.le_trans hl hbc)

theorem blind_iff (n : Nat) :
    Minimum G ws 0 n ↔ (∀ i : I, n ≤ risk ws i) ∧ ∃ j, risk ws j = n := by
  rw [minimum_iff]
  simp [joint, risk]

theorem one_iff (n : Nat) :
    Minimum G ws 1 n ↔ (∀ i j : I, n ≤ joint ws i [j]) ∧
      ∃ i j : I, joint ws i [j] = n := by
  have same (i : I) : joint ws i [] = joint ws i [i] := by simp [joint]
  have cases1 (t : List I) (ht : t.length ≤ 1) : t = [] ∨ ∃ j, t = [j] := by
    cases t with
    | nil => exact Or.inl rfl
    | cons j t =>
      have h : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at ht; omega)
      exact Or.inr ⟨j, by rw [h]⟩
  rw [minimum_iff]
  constructor
  · rintro ⟨h, i, t, ht, he⟩
    refine ⟨fun i j => h i [j] (Nat.le_refl _), ?_⟩
    rcases cases1 t ht with rfl | ⟨j, rfl⟩
    · exact ⟨i, i, (same i).symm.trans he⟩
    · exact ⟨i, j, he⟩
  · rintro ⟨h, i, j, he⟩
    refine ⟨?_, i, [j], Nat.le_refl _, he⟩
    intro k t ht
    rcases cases1 t ht with rfl | ⟨l, rfl⟩
    · rw [same]
      exact h k k
    · exact h k l

namespace Example

def network : Network (Fin 3) where
  lanes := [0,1,2]
  once := by decide
  seed := 0
  K := fun _ => 1
  positive := by decide

/-- Live sets {0} and {1,2} with equal mass. -/
def splitLaw : List (World (Fin 3)) := [
  ⟨3, fun i => i != 0, 0, rfl⟩,
  ⟨3, fun i => i == 0, 1, rfl⟩]

/-- All six nonempty proper live sets with equal mass. -/
def sixLaw : List (World (Fin 3)) := [
  ⟨1, fun i => i != 0, 0, rfl⟩,
  ⟨1, fun i => i != 1, 1, rfl⟩,
  ⟨1, fun i => i != 2, 2, rfl⟩,
  ⟨1, fun i => i == 0, 1, rfl⟩,
  ⟨1, fun i => i == 1, 0, rfl⟩,
  ⟨1, fun i => i == 2, 0, rfl⟩]

theorem same_marginals :
    capacity network = 3 ∧ mass splitLaw = 6 ∧ mass sixLaw = 6 ∧
    ∀ i, risk splitLaw i = 3 ∧ risk sixLaw i = 3 := by
  decide

/-- With no observations both optimal losses are 3/6. One recorded bit
separates them into 0 and 1/6. Two observations suffice in both laws. -/
theorem optimal_losses :
    Minimum network splitLaw 0 3 ∧ Minimum network sixLaw 0 3 ∧
    Minimum network splitLaw 1 0 ∧ Minimum network sixLaw 1 1 ∧
    Minimum network splitLaw 2 0 ∧ Minimum network sixLaw 2 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (blind_iff ..).mpr ⟨by decide, 0, by decide⟩
  · exact (blind_iff ..).mpr ⟨by decide, 0, by decide⟩
  · exact (one_iff ..).mpr ⟨by decide, 0, 1, by decide⟩
  · exact (one_iff ..).mpr ⟨by decide, 0, 1, by decide⟩
  · exact (zero_iff ..).mpr ⟨0, [1,2], by decide, by decide⟩
  · exact (zero_iff ..).mpr ⟨0, [1,2], by decide, by decide⟩

end Example
end Relay.Markets.Probe

import Std

/-!
# Replaying a schedule from a different initial stock

One event attempts to move a unit. A failed link is treated as an idle
event in both copies. A whole sweep, slot or epoch is a list of events.
The indexing type of the buffers can be empty. Capacities may differ.
-/
namespace Routing.AgeStore

abbrev Stock (ι : Type) := ι → Nat

inductive Event (ι : Type) where
  | idle
  | direct
  | inject (i : ι)
  | move (i j : ι)
  | exit (i : ι)

variable {ι : Type}

/-- Resolve the link bit independently of the contents of the buffers. -/
def attempt (e : Event ι) (live : Bool) : Event ι := if live then e else .idle

structure Result (ι : Type) where
  stock : Stock ι
  admitted : Nat
  delivered : Nat

def Below (x y : Stock ι) := ∀ i, x i ≤ y i

def empty : Stock ι := fun _ => 0

def total (sites : List ι) (x : Stock ι) := (sites.map x).sum

variable {x y cap : Stock ι} {sites : List ι}

theorem total_mono (sites : List ι) (h : Below x y) : total sites x ≤ total sites y := by
  induction sites with
  | nil => exact Nat.le_refl _
  | cons i _ ih => exact Nat.add_le_add (h i) ih

theorem total_empty (sites : List ι) : total sites empty = 0 := by
  induction sites with
  | nil => rfl
  | cons i sites ih => exact (Nat.zero_add _).trans ih

variable [DecidableEq ι]

def inc (x : Stock ι) (i : ι) : Stock ι := fun k => if k = i then x k + 1 else x k

def dec (x : Stock ι) (i : ι) : Stock ι := fun k => if k = i then x k - 1 else x k

def step (cap : Stock ι) (x : Stock ι) : Event ι → Result ι
  | .idle => ⟨x, 0, 0⟩
  | .direct => ⟨x, 1, 1⟩
  | .inject i => if x i < cap i then ⟨inc x i, 1, 0⟩ else ⟨x, 0, 0⟩
  | .move i j =>
      if 0 < x i ∧ x j < cap j then ⟨inc (dec x i) j, 0, 0⟩ else ⟨x, 0, 0⟩
  | .exit i => if 0 < x i then ⟨dec x i, 0, 1⟩ else ⟨x, 0, 0⟩

def run (cap : Stock ι) (x : Stock ι) : List (Event ι) → Result ι
  | [] => ⟨x, 0, 0⟩
  | e :: es =>
    let a := step cap x e
    let b := run cap a.stock es
    ⟨b.stock, a.admitted + b.admitted, a.delivered + b.delivered⟩

/-- If only one copy transfers, the order is strict at the coordinate
whose update could otherwise reverse it. -/
theorem step_mono (cap : Stock ι) (h : Below x y) (e : Event ι) :
    Below (step cap x e).stock (step cap y e).stock := by
  intro k
  have hk := h k
  cases e with
  | idle | direct => exact hk
  | inject i | exit i =>
    have hi := h i
    simp only [step]
    split <;> split <;> simp only [inc, dec]
    repeat' split
    all_goals subst_vars <;> omega
  | move i j =>
    have hi := h i
    have hj := h j
    simp only [step]
    split <;> split <;> simp only [inc, dec]
    repeat' split
    all_goals subst_vars <;> omega

theorem step_valid (h : Below x cap) (e : Event ι) : Below (step cap x e).stock cap := by
  intro k
  have hk := h k
  cases e with
  | idle | direct => exact hk
  | inject i | exit i | move i j =>
    simp only [step]
    split <;> simp only [inc, dec]
    repeat' split
    all_goals subst_vars <;> omega

theorem step_counts (cap : Stock ι) (h : Below x y) (e : Event ι) :
    (step cap y e).admitted ≤ (step cap x e).admitted ∧
    (step cap x e).delivered ≤ (step cap y e).delivered := by
  cases e with
  | idle | direct => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | inject i | exit i | move i j =>
    have := h i
    simp only [step]
    split <;> split <;> simp_all <;> omega

theorem run_valid (h : Below x cap) (es : List (Event ι)) : Below (run cap x es).stock cap := by
  induction es generalizing x with
  | nil => exact h
  | cons e _ ih => exact ih (step_valid h e)

theorem run_mono (cap : Stock ι) (h : Below x y) (es : List (Event ι)) :
    Below (run cap x es).stock (run cap y es).stock ∧
    (run cap y es).admitted ≤ (run cap x es).admitted ∧
    (run cap x es).delivered ≤ (run cap y es).delivered := by
  induction es generalizing x y with
  | nil => exact ⟨h, Nat.le_refl _, Nat.le_refl _⟩
  | cons e _ ih =>
    obtain ⟨a, d⟩ := step_counts cap h e
    obtain ⟨h', a', d'⟩ := ih (step_mono cap h e)
    exact ⟨h', Nat.add_le_add a a', Nat.add_le_add d d'⟩

/-- Concatenation permits grouping the same attempts into slots or epochs. -/
theorem run_append (cap x : Stock ι) (u v : List (Event ι)) :
    run cap x (u ++ v) =
      let a := run cap x u
      let b := run cap a.stock v
      ⟨b.stock, a.admitted + b.admitted, a.delivered + b.delivered⟩ := by
  induction u generalizing x with
  | nil => simp [run]
  | cons e _ ih => simp [run, ih, Nat.add_assoc]

variable (uniq : sites.Nodup) (cover : ∀ i, i ∈ sites)

include uniq in
theorem total_change (i : ι) (mem : i ∈ sites) (other : ∀ k, k ≠ i → x k = y k) :
    total sites x + y i = total sites y + x i := by
  induction sites with
  | nil => simp at mem
  | cons a as ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp uniq
    by_cases eq : a = i
    · subst a
      have same : as.map x = as.map y :=
        List.map_congr_left (fun k hk => other k (fun e => fresh (e ▸ hk)))
      simp only [total, List.map_cons, List.sum_cons, same]
      omega
    · have mem' : i ∈ as := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      have same := ih tail mem'
      simp only [total, List.map_cons, List.sum_cons, other a eq] at same ⊢
      omega

include uniq cover

theorem total_inc (x : Stock ι) (i : ι) : total sites (inc x i) = total sites x + 1 := by
  have h := total_change (x := x) (y := inc x i) uniq i (cover i)
    (fun _ ne => by simp [inc, ne])
  have eq : inc x i i = x i + 1 := by simp [inc]
  omega

theorem total_dec (i : ι) (pos : 0 < x i) : total sites (dec x i) + 1 = total sites x := by
  have h := total_change (x := x) (y := dec x i) uniq i (cover i)
    (fun _ ne => by simp [dec, ne])
  have eq : dec x i i = x i - 1 := by simp [dec]
  omega

theorem step_conserve (cap x : Stock ι) (e : Event ι) :
    total sites (step cap x e).stock + (step cap x e).delivered =
      total sites x + (step cap x e).admitted := by
  cases e with
  | idle | direct => rfl
  | inject i =>
    simp only [step]
    split
    · exact total_inc uniq cover x i
    · rfl
  | exit i =>
    simp only [step]
    split
    · exact total_dec uniq cover i (by assumption)
    · rfl
  | move i j =>
    simp only [step]
    split
    · rename_i h
      exact (total_inc uniq cover (dec x i) j).trans (total_dec uniq cover i h.1)
    · rfl

theorem conserve (cap x : Stock ι) (es : List (Event ι)) :
    total sites (run cap x es).stock + (run cap x es).delivered =
      total sites x + (run cap x es).admitted := by
  induction es generalizing x with
  | nil => rfl
  | cons e _ ih =>
    have left := step_conserve uniq cover cap x e
    have right := ih (step cap x e).stock
    simp only [run]
    omega

/-- The excess starting stock is partitioned into three nonnegative
quantities, measured at the end of any common prefix. -/
theorem coupling (cap : Stock ι) (h : Below x y) (es : List (Event ι)) :
    let a := run cap x es
    let b := run cap y es
    Below a.stock b.stock ∧ b.admitted ≤ a.admitted ∧ a.delivered ≤ b.delivered ∧
    (b.delivered - a.delivered) + (total sites b.stock - total sites a.stock) +
      (a.admitted - b.admitted) = total sites y - total sites x := by
  obtain ⟨hx, ha, hd⟩ := run_mono cap h es
  refine ⟨hx, ha, hd, ?_⟩
  have before := total_mono sites h
  have after := total_mono sites hx
  have left := conserve uniq cover cap x es
  have right := conserve uniq cover cap y es
  omega

/-- Replacing a feasible initial stock by empty queues loses at most
the number of initially resident packets, hence at most all places. -/
theorem empty_replay (h : Below x cap) (es : List (Event ι)) :
    (run cap empty es).delivered ≤ (run cap x es).delivered ∧
    (run cap x es).delivered ≤ (run cap empty es).delivered + total sites x ∧
    total sites x ≤ total sites cap := by
  obtain ⟨_, _, hd, eq⟩ := coupling uniq cover cap (x := empty) (y := x)
    (fun _ => Nat.zero_le _) es
  refine ⟨hd, ?_, total_mono sites h⟩
  rw [total_empty] at eq
  omega

/-- No order between the two starts is required. Reverse the roles
for the other direction of the absolute bound. -/
theorem replay (h : Below x cap) (y : Stock ι) (es : List (Event ι)) :
    (run cap x es).delivered ≤ (run cap y es).delivered + total sites cap := by
  obtain ⟨_, hx, size⟩ := empty_replay uniq cover h es
  have hy := (run_mono cap (x := empty) (y := y) (fun _ => Nat.zero_le _) es).2.2
  omega

omit uniq cover in
theorem closed_copies (es : List (Event ι)) (closed : (run cap y es).stock = y) (n : Nat) :
    (run cap y (List.replicate n es).flatten).delivered = n * (run cap y es).delivered := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, run_append, closed, ih, Nat.succ_mul]
    exact Nat.add_comm _ _

/-- The error is paid once, regardless of the number of repetitions. -/
theorem cycle_replay (hx : Below x cap) (hy : Below y cap)
    (es : List (Event ι)) (closed : (run cap y es).stock = y) (n : Nat) :
    let actual := (run cap x (List.replicate n es).flatten).delivered
    let ideal := n * (run cap y es).delivered
    actual ≤ ideal + total sites cap ∧ ideal ≤ actual + total sites cap := by
  rw [← closed_copies es closed n]
  exact ⟨replay uniq cover hx y _, replay uniq cover hy x _⟩

/-- The same period earns the same deliveries at every feasible stock
it fixes, even if those stocks lie in different communicating classes. -/
theorem closed_unique (hx : Below x cap) (hy : Below y cap) (es : List (Event ι))
    (cx : (run cap x es).stock = x) (cy : (run cap y es).stock = y) :
    (run cap x es).delivered = (run cap y es).delivered := by
  let n := total sites cap + 1
  have gap := cycle_replay uniq cover hx hy es cy n
  dsimp only at gap
  rw [closed_copies es cx n] at gap
  have cancel (a b : Nat) (le : n * a ≤ n * b + total sites cap) : a ≤ b := by
    apply Nat.le_of_not_gt
    intro lt
    have strict := Nat.mul_le_mul_left n (show b + 1 ≤ a from lt)
    rw [Nat.mul_succ] at strict
    have large : total sites cap < n := Nat.lt_succ_self _
    omega
  exact Nat.le_antisymm (cancel _ _ gap.1) (cancel _ _ gap.2)

variable {W : Type}

/-- A posterior with integer masses after clearing denominators.
Each mask w gets the event word obtained by resolving the commands there. -/
def reward (masks : List W) (mass : W → Nat) (cap : Stock ι)
    (start : W → Stock ι) (events : W → List (Event ι)) :=
  total masks (fun w => mass w * (run cap (start w) (events w)).delivered)

omit uniq cover in
theorem reward_append (masks : List W) (mass : W → Nat) (cap : Stock ι)
    (start : W → Stock ι) (u v : W → List (Event ι)) :
    reward masks mass cap start (fun w => u w ++ v w) =
      reward masks mass cap start u +
      reward masks mass cap (fun w => (run cap (start w) (u w)).stock) v := by
  induction masks with
  | nil => rfl
  | cons w _ ih =>
    simp only [reward, total, List.map_cons, List.sum_cons, run_append, Nat.mul_add] at ih ⊢
    omega

/-- Uniform error for the joint graph. The initial stores may vary with
the mask. After normalization the error is again at most all places. -/
theorem weighted_replay (masks : List W) (mass : W → Nat)
    {start : W → Stock ι} (valid : ∀ w, Below (start w) cap)
    (other : W → Stock ι) (events : W → List (Event ι)) :
    reward masks mass cap start events ≤
      reward masks mass cap other events + total masks mass * total sites cap := by
  induction masks with
  | nil => simp [reward, total]
  | cons w _ ih =>
    have hw := Nat.mul_le_mul_left (mass w) (replay uniq cover (valid w) (other w) (events w))
    rw [Nat.mul_add] at hw
    simp only [reward, total, List.map_cons, List.sum_cons, Nat.add_mul] at hw ih ⊢
    omega

/-- Transfer a scaled lower bound at a reference vertex to the same
word from the actual stores. The graph need not reach the reference. -/
theorem transfer_lower (masks : List W) (mass : W → Nat)
    {base : W → Stock ι} (valid : ∀ w, Below (base w) cap)
    (actual : W → Stock ι) (events : W → List (Event ι))
    {p q loss : Int} {k : Nat} (pos : 0 ≤ q)
    (bound : p * ↑k ≤ q * ↑(reward masks mass cap base events) + loss) :
    p * ↑k ≤ q * ↑(reward masks mass cap actual events) + loss +
      q * ↑(total masks mass * total sites cap) := by
  have h := Int.ofNat_le.mpr (weighted_replay uniq cover masks mass valid actual events)
  have scaled := Int.mul_le_mul_of_nonneg_left h pos
  rw [Int.natCast_add, Int.mul_add] at scaled
  omega

end Routing.AgeStore

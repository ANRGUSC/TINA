import Sea.Lanes
import Sea.Renewal

/-!
# Long holds favor queue-only decisions after enough redraws

Both systems retain their own queues, installed lanes and counters.
A common mask is fixed throughout each hold. The competing controller
can inspect the first mask. At each later boundary it sees the full past
and both states, then selects a lane before the next copy or redraw.
-/

namespace Routing.Lanes

open Decision Epoch Renewal

variable {n L : Nat}

/-- The common mask and two physical states at the end of a nonempty epoch. -/
structure Joint (n : Nat) where
  last : Mask n
  sender : State n
  controller : State n
  ok : Compatible last sender.q

/-- A transition uses the literal slot dynamics on both sides. -/
def advance (hL : 2 ≤ L) (s t : State n) (a : Fin n) (X : Mask n) : Joint n :=
  ⟨X, walk X s L, block L t ⟨a,X⟩, walk_compatible X s (by omega)⟩

def process (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L) :
    Process (Joint n) (Fin n) (Mask n) where
  law := P
  old := Joint.last
  step s := advance hL s.sender s.controller
  remote s a X := charge L s.controller.q s.controller.old a X
  localCost s _ X := (walk X s.sender L).loss - s.sender.loss
  start := advance hL (start b) (start b)
  firstR a X := charge L (fun _ => false) b a X
  firstG _ X := (walk X (start b) L).loss

theorem faithful (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L) :
    Faithful (process P b hL) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- On an all-dead mask count the vacant controller buffers, plus one
for the sender's possible first loss at the next boundary. -/
def account (s : Joint n) : Nat :=
  if pop s.last = 0 then n - pop s.controller.q + 1 else potential s.last s.sender

theorem flag_le_account (s : Joint n) :
    (s.sender.q s.sender.old).toNat ≤ account s := by
  unfold account
  rcases Nat.eq_zero_or_pos (pop s.last) with hx | hx
  · rw [if_pos hx]
    have := Bool.toNat_le (s.sender.q s.sender.old)
    omega
  · rw [if_neg (Nat.ne_of_gt hx)]
    exact flag_le_potential _ _ hx s.ok

/-- A miss is informative for the comparison only if another exit is live. -/
def miss (a : Fin n) (X : Mask n) : Nat :=
  if pop X = 0 then 0 else (!X a).toNat

/-- The same bound pays for initialization and for each subsequent redraw. -/
def burden (X : Mask n) := n - pop X

private theorem no_exit (hL : 2 ≤ L) (t : State n) (a : Fin n) (X : Mask n)
    (hx : pop X = 0) :
    L + (n - pop (block L t ⟨a,X⟩).q) =
      charge L t.q t.old a X + (n - pop t.q) := by
  have he : (block L t ⟨a,X⟩).q = residue t.q a X := by
    rw [block_eq_epoch hL]
    rfl
  rw [he, (pop_eq_zero_iff X).mp hx]
  have := charge_empty hL t.q t.old a
  have := pop_le t.q
  have := pop_le (residue t.q a (fun _ => false))
  omega

theorem copy (hL : 2 ≤ L) (s : Joint n) (a : Fin n) :
    (walk s.last s.sender L).loss - s.sender.loss +
      account (advance hL s.sender s.controller a s.last) ≤
      charge L s.controller.q s.controller.old a s.last + account s := by
  have h := walk_limits s.last s.sender L
  simp only [account, advance]
  rcases Nat.eq_zero_or_pos (pop s.last) with hx | hx
  · rw [if_pos hx, if_pos hx]
    have := no_exit hL s.controller a s.last hx
    omega
  · rw [if_neg (Nat.ne_of_gt hx), if_neg (Nat.ne_of_gt hx)]
    have := walk_spends s.last s.sender L hx s.ok
    omega

/-- The entering flag pays for a possible first-slot loss on a redraw.
On an all-dead mask an empty installed lane admits the first offer,
leaving one unit to fund the flag at the next boundary. -/
theorem onset (hL : 2 ≤ L) (s t : State n) (a : Fin n) (X : Mask n) :
    (walk X s L).loss - s.loss + account (advance hL s t a X) + (L-1) * miss a X ≤
      charge L t.q t.old a X + burden X + (s.q s.old).toNat := by
  have h := walk_limits X s L
  simp only [account, advance, miss, burden]
  rcases Nat.eq_zero_or_pos (pop X) with hx | hx
  · simp only [hx, if_true, Nat.mul_zero]
    have := no_exit hL t a X hx
    have := walk_first X s (k := L) (by omega)
    omega
  · simp only [if_neg (Nat.ne_of_gt hx)]
    have := walk_redraw_flag X s L hx
    have := charge_lower L t.q t.old a X
    omega

theorem redraw (hL : 2 ≤ L) (s : Joint n) (a : Fin n) (X : Mask n) :
    (walk X s.sender L).loss - s.sender.loss +
      account (advance hL s.sender s.controller a X) + (L-1) * miss a X ≤
      charge L s.controller.q s.controller.old a X + burden X + account s :=
  Nat.le_trans (onset hL s.sender s.controller a X) (Nat.add_le_add_left (flag_le_account s) _)

theorem first (hL : 2 ≤ L) (b a : Fin n) (X : Mask n) :
    (walk X (start b) L).loss + account (advance hL (start b) (start b) a X) ≤
      charge L (fun _ => false) b a X + burden X := by
  have h := onset hL (start b) (start b) a X
  change (walk X (start b) L).loss - 0 + account (advance hL (start b) (start b) a X)
      + (L-1) * miss a X ≤ charge L (fun _ => false) b a X + burden X + 0 at h
  omega

/-- Each held choice must miss often enough under an independent redraw.
The law need not be symmetric, independent across exits or free of outages. -/
theorem certificate (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L) (δ : Nat)
    (gap : ∀ a, P.total burden + δ ≤ (L-1) * P.total (miss a)) :
    Certificate (process P b hL) account δ (P.total burden) where
  copy := copy hL
  redraw s a := by
    have h := P.total_le (fun X _ => redraw hL s a X)
    rw [Law.total_add, ← Law.scale, Law.total_add P _ (fun _ => account s),
      Law.total_const, Law.total_add P _ burden] at h
    have ht := Nat.le_trans (Nat.add_le_add_left (gap a) _) h
    change P.total (fun X => (walk X s.sender L).loss - s.sender.loss +
        account (advance hL s.sender s.controller a X)) + δ ≤
      P.total (charge L s.controller.q s.controller.old a) + P.mass * account s
    omega
  initial α := by
    have h := P.total_le (fun X _ => first hL b (α X) X)
    rw [Law.total_add (P := P) (fun X => charge L _ b (α X) X) burden] at h
    exact h

/-- Queue-only execution along an exogenous mask sequence. -/
def send (L : Nat) (s : State n) (xs : List (Mask n)) : State n :=
  xs.foldl (fun z X => walk X z L) s

abbrev Strategy (n : Nat) := Policy (Joint n) (Fin n) (Mask n)

theorem sender_play (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L) (π : Strategy n)
    (s : Joint n) (h : List (Fin n × Mask n)) (xs : List (Mask n)) :
    ((process P b hL).play π s h xs).sender = send L s.sender xs := by
  induction xs generalizing s h with
  | nil => rfl
  | cons X xs ih =>
    rw [Process.play]
    exact ih _ _

/-- No choice or feedback from the held controller enters this total. -/
theorem total_sender (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L)
    (c r t : Nat) (α : Mask n → Fin n) (π : Strategy n) :
    (process P b hL).totalG c r t α π =
      (process P b hL).traces c r t (fun X xs => (send L (start b) (X::xs)).loss) := by
  let R := process P b hL
  have step : ∀ s a X, (R.step s a X).sender.loss = s.sender.loss + R.localCost s a X :=
    fun s _ X => (Nat.add_sub_of_le (walk_limits X s.sender L).1).symm
  rw [Process.totalG, (faithful P b hL).total_stat c r t α π
    (process P b hL).firstG (process P b hL).localCost
    (fun s => s.sender.loss) (fun _ _ => rfl) step]
  apply congrArg (R.traces c r t)
  funext X xs
  rw [Process.finish, sender_play]
  rfl

/-- The remote cost is the actual cumulative loss in the held slot replay. -/
theorem total_controller (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L)
    (c r t : Nat) (α : Mask n → Fin n) (π : Strategy n) :
    (process P b hL).totalR c r t α π =
      (process P b hL).traces c r t (fun X xs =>
        ((process P b hL).finish α π X xs).controller.loss) := by
  refine (faithful P b hL).total_stat c r t α π _ _ (fun s => s.controller.loss) ?_ ?_
  · intro a X
    change (block L (start b) ⟨a,X⟩).loss = _
    rw [block_loss hL, show (start b).loss = 0 from rfl, Nat.zero_add]
    rfl
  · exact fun s a X => block_loss hL s.controller ⟨a,X⟩

/-- Any uniform positive redraw surplus wins after enough boundaries.
At positive weights, divide both sides by W [W (c+r)]^t to compare means. -/
theorem strict (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L)
    (δ c r t : Nat) (α : Mask n → Fin n) (π : Strategy n) (hW : 0 < P.mass)
    (gap : ∀ a, P.total burden + δ ≤ (L-1) * P.total (miss a))
    (ht : (c+r) * P.total burden < t*r*δ) :
    (process P b hL).traces c r t (fun X xs => (send L (start b) (X::xs)).loss) <
      (process P b hL).traces c r t (fun X xs =>
        ((process P b hL).finish α π X xs).controller.loss) := by
  rw [← total_sender P b hL c r t α π, ← total_controller]
  exact (certificate P b hL δ gap).strict c r t α π hW ht

/-- This test scales unchanged under a common rescaling of all mask weights,
or of the copy and redraw weights. Each lane enters through its own miss mass. -/
theorem strict_test (P : Law (Mask n)) (b : Fin n) (hL : 2 ≤ L)
    (c r t : Nat) (α : Mask n → Fin n) (π : Strategy n) (hW : 0 < P.mass)
    (test : ∀ a, (c+r+t*r) * P.total burden < t*r * ((L-1) * P.total (miss a))) :
    (process P b hL).traces c r t (fun X xs => (send L (start b) (X::xs)).loss) <
      (process P b hL).traces c r t (fun X xs =>
        ((process P b hL).finish α π X xs).controller.loss) := by
  letI : Nonempty (Fin n) := ⟨b⟩
  let f := fun a => (L-1) * P.total (miss a)
  have h : (c+r+t*r) * P.total burden < t*r * least f := test (argmin f)
  rw [Nat.add_mul] at h
  have hmin : P.total burden ≤ least f :=
    Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h))
  apply strict P b hL (least f - P.total burden) c r t α π hW
  · intro a
    rw [Nat.add_sub_of_le hmin]
    exact least_le f a
  · rw [Nat.mul_sub]
    omega

/-- Every lane can be blocked while a different lane works. Full support
is sufficient for this property as soon as there are at least two lanes. -/
theorem miss_pos (P : Law (Mask n)) (hn : 2 ≤ n) (support : ∀ X, P.live X)
    (a : Fin n) : 0 < P.total (miss a) := by
  let i : Fin n := if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hi : i ≠ a := by
    intro h
    have he := congrArg Fin.val h
    unfold i at he
    split at he <;> simp at he <;> omega
  let X : Mask n := fun j => decide (i = j)
  have hx : 0 < pop X :=
    List.countP_pos_iff.mpr ⟨i, by simp [List.finRange, List.mem_ofFn], by simp [X]⟩
  have he : miss a X = 1 := by simp [miss, Nat.ne_of_gt hx, X, hi]
  have h := P.term_le (miss a) (support X).1
  rw [he, Nat.mul_one] at h
  exact Nat.lt_of_lt_of_le (support X).2 h

private theorem full_mass (P : Law (Mask n)) (support : ∀ X, P.live X) : 0 < P.mass := by
  have h := P.term_le (fun _ => 1) (support (fun _ => false)).1
  rw [Nat.mul_one] at h
  exact Nat.lt_of_lt_of_le (support _).2 h

/-- A simple integral threshold for every full-support law, including a
positive all-dead probability. Using the actual miss masses in `strict`
can substantially lower the sufficient hold and horizon. -/
theorem strict_full_support (P : Law (Mask n)) (b : Fin n) (hn : 2 ≤ n)
    (support : ∀ X, P.live X) (hL : P.total burden + 2 ≤ L)
    (c r t : Nat) (α : Mask n → Fin n) (π : Strategy n)
    (ht : (c+r) * P.total burden < t*r) :
    let R := process P b (L := L) (by omega)
    R.traces c r t (fun X xs => (send L (start b) (X::xs)).loss) <
      R.traces c r t (fun X xs => (R.finish α π X xs).controller.loss) := by
  apply strict P b (by omega) 1 c r t α π (full_mass P support)
  · intro a
    exact Nat.le_trans (by omega : P.total burden + 1 ≤ L-1)
      (Nat.le_mul_of_pos_right _ (miss_pos P hn support a))
  · simpa only [Nat.mul_one] using ht

/-- At any positive redraw rate the same sufficiently long hold works
simultaneously for all horizons of at least two epochs. -/
theorem strict_long (P : Law (Mask n)) (b : Fin n) (hn : 2 ≤ n)
    (support : ∀ X, P.live X) (c r t : Nat) (hr : 0 < r) (ht : 0 < t)
    (hL : (c+r+1) * P.total burden + 2 ≤ L) (α : Mask n → Fin n) (π : Strategy n) :
    let R := process P b (L := L) (by omega)
    R.traces c r t (fun X xs => (send L (start b) (X::xs)).loss) <
      R.traces c r t (fun X xs => (R.finish α π X xs).controller.loss) := by
  apply strict_test P b (by omega) c r t α π (full_mass P support)
  intro a
  have pos := Nat.mul_pos ht hr
  calc
    (c+r+t*r) * P.total burden ≤ t*r * ((c+r+1) * P.total burden) := by
      rw [← Nat.mul_assoc, Nat.mul_add (t*r), Nat.mul_one]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _)
    _ < t*r * (L-1) := Nat.mul_lt_mul_of_pos_left (by omega) pos
    _ ≤ t*r * ((L-1) * P.total (miss a)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (miss_pos P hn support a))

end Routing.Lanes

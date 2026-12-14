import Sea.Renewal

/-!
# Conditional cost comparison for any placement of redraws

Flags run in chronological order after the first mask. A true flag draws
afresh and a false flag copies. A copy still has weight W, the mass of
the law, so all words of the same length have the same normalizer. These
words describe the source of each mask, including redraws that repeat
their predecessor.
-/

namespace Routing.Renewal

open Decision

variable {S A M : Type}

namespace Process

variable (P : Process S A M)

/-- Conditional cost sum from an arbitrary joint state. -/
def flagTail (P : Process S A M) (π : Policy S A M) (d : S → A → M → Nat) :
    List Bool → S → List (A × M) → Nat
  | [], _, _ => 0
  | b :: bs, s, h =>
    let a := π s h
    P.branch (!b).toNat b.toNat (P.old s) (fun m =>
      P.law.mass^bs.length * d s a m +
      P.flagTail π d bs (P.step s a m) ((a,m) :: h))

def flags (bs : List Bool) (α : M → A) (π : Policy S A M)
    (d₀ : A → M → Nat) (d : S → A → M → Nat) : Nat :=
  P.law.total (fun m =>
    P.law.mass^bs.length * d₀ (α m) m +
    P.flagTail π d bs (P.start (α m) m) [(α m,m)])

def flagsR (bs : List Bool) (α : M → A) (π : Policy S A M) : Nat :=
  P.flags bs α π P.firstR P.remote

def flagsG (bs : List Bool) (α : M → A) (π : Policy S A M) : Nat :=
  P.flags bs α π P.firstG P.localCost

end Process

private theorem flag_mass (b : Bool) : (!b).toNat + b.toNat = 1 := by
  cases b <;> rfl

private theorem flag_count (b : Bool) (bs : List Bool) :
    (b :: bs).count true = bs.count true + b.toNat := by
  cases b <;> simp

private theorem flag_shift (w δ : Nat) (bs : List Bool) :
    w * (bs.count true * δ * w^(bs.length-1)) = bs.count true * δ * w^bs.length := by
  cases bs with
  | nil => simp
  | cons b bs =>
    rw [List.length_cons, Nat.succ_sub_one, Nat.pow_succ]
    ac_rfl

namespace Certificate

variable {P : Process S A M} {V : S → Nat} {δ I : Nat} (K : Certificate P V δ I)

include K

theorem flagTail_bound (bs : List Bool) (π : Policy S A M) (s : S) (h : List (A × M)) :
    P.flagTail π P.localCost bs s h + bs.count true * δ * P.law.mass^(bs.length-1) ≤
    P.flagTail π P.remote bs s h + P.law.mass^bs.length * V s := by
  induction bs generalizing s h with
  | nil => simp [Process.flagTail]
  | cons b bs ih =>
    have later := P.branch_le (!b).toNat b.toNat (P.old s) (fun m =>
      ih (P.step s (π s h) m) ((π s h,m) :: h))
    rw [Process.branch_add, Process.branch_const, flag_mass, Nat.mul_one, flag_shift,
      Process.branch_add, Process.branch_scale] at later
    have current := K.one (!b).toNat b.toNat s (π s h)
    rw [flag_mass, Nat.mul_one] at current
    have joined := joinCosts current later
    rw [Process.flagTail, Process.flagTail, Process.branch_add, Process.branch_add,
      Process.branch_scale, Process.branch_scale, List.length_cons, Nat.succ_sub_one,
      Nat.pow_succ, flag_count, Nat.add_mul, Nat.add_mul,
      Nat.mul_comm (b.toNat * δ) (P.law.mass^bs.length), Nat.mul_assoc _ P.law.mass (V s)]
    exact joined

/-- The initial choice can earn a stronger bound when its information is
limited. A constant α, for example, chooses without the first mask. -/
theorem bonus_bound (bs : List Bool) (α : M → A) (π : Policy S A M) (J : Nat)
    (h : P.law.total (fun m => P.firstG (α m) m + V (P.start (α m) m)) + J ≤
      P.law.total (fun m => P.firstR (α m) m) + I) :
    P.flagsG bs α π + (bs.count true * δ + J) * P.law.mass^bs.length ≤
    P.flagsR bs α π + I * P.law.mass^bs.length := by
  rw [Law.total_add] at h
  have later := P.law.total_le (fun m _ =>
    K.flagTail_bound bs π (P.start (α m) m) [(α m,m)])
  rw [Law.total_add, Law.total_const, flag_shift, Law.total_add, ← Law.scale] at later
  unfold Process.flagsG Process.flagsR Process.flags
  rw [Law.total_add, ← Law.scale, Law.total_add, ← Law.scale, Nat.add_mul,
    Nat.mul_comm J, Nat.mul_comm I]
  exact joinCosts h later

/-- Each redraw contributes δ / W, and one initial allowance I / W is
paid for the whole path. The inequality is conditional on the flag word. -/
theorem flags_bound (bs : List Bool) (α : M → A) (π : Policy S A M) :
    P.flagsG bs α π + bs.count true * δ * P.law.mass^bs.length ≤
    P.flagsR bs α π + I * P.law.mass^bs.length :=
  K.bonus_bound bs α π 0 (K.initial α)

end Certificate

/-! ## Averaging placements -/

/-- Sum over all words of length n, with weight c per copy and r per
redraw. The recursion keeps every placement, including paths of weight 0. -/
def mixFlags (c r : Nat) : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | n+1, f => c * mixFlags c r n (fun bs => f (false :: bs)) +
    r * mixFlags c r n (fun bs => f (true :: bs))

namespace mixFlags

theorem mass (c r n : Nat) :
    mixFlags c r n (fun _ => 1) = (c+r)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mixFlags, ih, ← Nat.add_mul, Nat.pow_succ, Nat.mul_comm]

theorem add (c r n : Nat) (f g : List Bool → Nat) :
    mixFlags c r n (fun bs => f bs + g bs) = mixFlags c r n f + mixFlags c r n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [mixFlags]
    rw [ih (fun bs => f (false :: bs)) (fun bs => g (false :: bs)),
      ih (fun bs => f (true :: bs)) (fun bs => g (true :: bs))]
    simp only [Nat.mul_add]
    omega

theorem scale (c r n k : Nat) (f : List Bool → Nat) :
    mixFlags c r n (fun bs => k * f bs) = k * mixFlags c r n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [mixFlags, ih, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem swap (c r n : Nat) (μ : Law M) (f : M → List Bool → Nat) :
    mixFlags c r n (fun bs => μ.total (fun m => f m bs)) =
      μ.total (fun m => mixFlags c r n (f m)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [mixFlags]
    rw [ih (fun m bs => f m (false :: bs)), ih (fun m bs => f m (true :: bs)),
      Law.total_add, ← Law.scale, ← Law.scale]

theorem constant_cost (c r n w d : Nat) :
    mixFlags c r n (fun bs => w^bs.length * d) = (w * (c+r))^n * d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [mixFlags, List.length_cons, Nat.pow_succ w, Nat.mul_assoc (w^_)]
    rw [ih, ← Nat.add_mul, Nat.pow_succ]
    ac_rfl

end mixFlags

namespace Process

variable (P : Process S A M)

theorem mix_tail (c r n : Nat) (π : Policy S A M) (d : S → A → M → Nat)
    (s : S) (h : List (A × M)) :
    mixFlags c r n (fun bs => P.flagTail π d bs s h) = P.tail c r π d n s h := by
  induction n generalizing s h with
  | zero => rfl
  | succ n ih =>
    rw [mixFlags, tail]
    simp only [flagTail, branch, Bool.not_false, Bool.not_true, Bool.toNat_true,
      Bool.toNat_false, Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [mixFlags.scale, mixFlags.add, mixFlags.constant_cost, ih, ← Nat.mul_assoc]
    congr 2
    rw [mixFlags.swap]
    simp only [mixFlags.add, mixFlags.constant_cost, ih]

/-- Integrating the conditional sums recovers the ordinary copy/redraw
process exactly. The policy in this identity is fixed across all words. -/
theorem mix_total (c r n : Nat) (α : M → A) (π : Policy S A M)
    (d₀ : A → M → Nat) (d : S → A → M → Nat) :
    mixFlags c r n (fun bs => P.flags bs α π d₀ d) = P.total c r n α π d₀ d := by
  unfold flags total
  rw [mixFlags.swap]
  simp only [mixFlags.add, mixFlags.constant_cost, P.mix_tail]

end Process

/-! ## Shared mask paths conditional on a word -/

namespace Process

variable (P : Process S A M)

def flagTree (P : Process S A M) : List Bool → M → (List M → Nat) → Nat
  | [], _, f => f []
  | b :: bs, x, f =>
    P.branch (!b).toNat b.toNat x (fun m => P.flagTree bs m (fun ms => f (m :: ms)))

def flagTraces (bs : List Bool) (f : M → List M → Nat) : Nat :=
  P.law.total (fun m => P.flagTree bs m (f m))

theorem flagTree_const (bs : List Bool) (m : M) (k : Nat) :
    P.flagTree bs m (fun _ => k) = P.law.mass^bs.length * k := by
  induction bs generalizing m with
  | nil => simp [flagTree]
  | cons b bs ih =>
    simp only [flagTree, ih, branch_const, flag_mass, Nat.mul_one, List.length_cons,
      Nat.pow_succ]
    ac_rfl

theorem flagTraces_mass (bs : List Bool) :
    P.flagTraces bs (fun _ _ => 1) = P.law.mass^(bs.length + 1) := by
  simp only [flagTraces, flagTree_const, Nat.mul_one, Law.total_const, Nat.pow_succ]
  ac_rfl

theorem flagTree_add (bs : List Bool) (m : M) (f g : List M → Nat) :
    P.flagTree bs m (fun ms => f ms + g ms) = P.flagTree bs m f + P.flagTree bs m g := by
  induction bs generalizing m f g with
  | nil => rfl
  | cons b bs ih =>
    simp only [flagTree]
    rw [← branch_add]
    apply congrArg (P.branch (!b).toNat b.toNat m)
    funext x
    exact ih x (fun ms => f (x :: ms)) (fun ms => g (x :: ms))

end Process

namespace Faithful

variable {P : Process S A M} (F : Faithful P)

include F

theorem flagTail_paths (bs : List Bool) (π : Policy S A M) (d : S → A → M → Nat)
    (s : S) (h : List (A × M)) :
    P.flagTail π d bs s h = P.flagTree bs (P.old s) (P.playCost π d s h) := by
  induction bs generalizing s h with
  | nil => rfl
  | cons b bs ih =>
    rw [Process.flagTail, Process.flagTree]
    apply congrArg (P.branch (!b).toNat b.toNat (P.old s))
    funext m
    simp only [Process.playCost]
    rw [P.flagTree_add bs m (fun _ => d s (π s h) m)
      (P.playCost π d (P.step s (π s h) m) ((π s h,m) :: h))]
    rw [Process.flagTree_const, ih, F.step]

theorem flags_paths (bs : List Bool) (α : M → A) (π : Policy S A M) (d₀ : A → M → Nat)
    (d : S → A → M → Nat) :
    P.flags bs α π d₀ d = P.flagTraces bs (P.cost α π d₀ d) := by
  unfold Process.flags Process.flagTraces
  apply congrArg P.law.total
  funext m
  unfold Process.cost
  rw [P.flagTree_add bs m (fun _ => d₀ (α m) m)
    (P.playCost π d (P.start (α m) m) [(α m,m)])]
  rw [Process.flagTree_const, F.flagTail_paths, F.start]

theorem flags_stat (bs : List Bool) (α : M → A) (π : Policy S A M)
    (d₀ : A → M → Nat) (d : S → A → M → Nat) (U : S → Nat)
    (hstart : ∀ a m, U (P.start a m) = d₀ a m)
    (hstep : ∀ s a m, U (P.step s a m) = U s + d s a m) :
    P.flags bs α π d₀ d = P.flagTraces bs (fun m ms => U (P.finish α π m ms)) := by
  rw [F.flags_paths]
  apply congrArg (P.flagTraces bs)
  funext m ms
  exact (P.finish_stat α π d₀ d U hstart hstep m ms).symm

end Faithful

/-! ## A flag entering the first epoch -/

namespace Certificate

variable {P : Process S A M} {V : S → Nat} {δ I : Nat} (K : Certificate P V δ I)

include K

/-- On a redraw into the initial epoch the first action can have a
stronger guarantee. All later flags are treated by the common certificate. -/
theorem enter_bound (b : Bool) (bs : List Bool) (α : M → A) (π : Policy S A M)
    (J : Nat) (hblind : b = true →
      P.law.total (fun m => P.firstG (α m) m + V (P.start (α m) m)) + J ≤
      P.law.total (fun m => P.firstR (α m) m) + I) :
    P.flagsG bs α π + (bs.count true * δ + b.toNat * J) * P.law.mass^bs.length ≤
    P.flagsR bs α π + I * P.law.mass^bs.length := by
  cases b with
  | false => simpa using K.flags_bound bs α π
  | true => simpa using K.bonus_bound bs α π J (hblind rfl)

/-- If either kind of redraw can cover the initial allowance on its own,
every word with at least one redraw gives a strict comparison. -/
theorem enter_strict (b : Bool) (bs : List Bool) (α : M → A) (π : Policy S A M)
    (J : Nat) (hblind : b = true →
      P.law.total (fun m => P.firstG (α m) m + V (P.start (α m) m)) + J ≤
      P.law.total (fun m => P.firstR (α m) m) + I)
    (hW : 0 < P.law.mass) (hδ : I < δ) (hJ : I < J) (hk : 0 < (b :: bs).count true) :
    P.flagsG bs α π < P.flagsR bs α π := by
  have gain : I < bs.count true * δ + b.toNat * J := by
    cases b with
    | false =>
      have hk' : 0 < bs.count true := by simpa using hk
      exact Nat.lt_of_lt_of_le hδ (Nat.le_trans (Nat.le_mul_of_pos_left _ hk')
        (Nat.le_add_right _ _))
    | true =>
      simpa only [Bool.toNat_true, Nat.one_mul] using
        Nat.lt_of_lt_of_le hJ (Nat.le_add_left J (bs.count true * δ))
  have scale := Nat.mul_lt_mul_of_pos_right gain (Nat.pow_pos hW (n := bs.length))
  exact Nat.lt_of_add_lt_add_right (Nat.lt_of_lt_of_le (Nat.add_lt_add_left scale _)
    (K.enter_bound b bs α π J hblind))

end Certificate

/-! ## Exact grouping by the number of redraws -/

/-- The *sum*, without binomial normalization, on all words with k
redraws among n transitions. -/
def slice (n k : Nat) (f : List Bool → Nat) : Nat :=
  mixFlags 1 1 n (fun bs => if bs.count true = k then f bs else 0)

namespace mixFlags

theorem mono (c r n : Nat) {f g : List Bool → Nat}
    (h : ∀ bs, bs.length = n → f bs ≤ g bs) :
    mixFlags c r n f ≤ mixFlags c r n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [mixFlags, mixFlags]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (ih fun bs hb => h (false :: bs) (by simp [hb])))
      (Nat.mul_le_mul_left _ (ih fun bs hb => h (true :: bs) (by simp [hb])))

theorem congr (c r n : Nat) {f g : List Bool → Nat}
    (h : ∀ bs, bs.length = n → f bs = g bs) :
    mixFlags c r n f = mixFlags c r n g :=
  Nat.le_antisymm (mono c r n fun bs hb => Nat.le_of_eq (h bs hb))
    (mono c r n fun bs hb => Nat.le_of_eq (h bs hb).symm)

private theorem strict (w : List Bool) {f g : List Bool → Nat}
    (h : ∀ bs, bs.length = w.length → f bs ≤ g bs) (hw : f w < g w) :
    mixFlags 1 1 w.length f < mixFlags 1 1 w.length g := by
  induction w generalizing f g with
  | nil => exact hw
  | cons b bs ih =>
    have le (v : Bool) : mixFlags 1 1 bs.length (fun xs => f (v :: xs)) ≤
        mixFlags 1 1 bs.length (fun xs => g (v :: xs)) :=
      mono 1 1 _ (fun xs hx => h (v :: xs) (by simp [hx]))
    have lt : mixFlags 1 1 bs.length (fun xs => f (b :: xs)) <
        mixFlags 1 1 bs.length (fun xs => g (b :: xs)) :=
      ih (fun xs hx => h (b :: xs) (by simp [hx])) hw
    rw [List.length_cons, mixFlags, mixFlags]
    simp only [Nat.one_mul]
    cases b with
    | false => exact Nat.add_lt_add_of_lt_of_le lt (le true)
    | true => exact Nat.add_lt_add_of_le_of_lt (le false) lt

private theorem weighted (c r n : Nat) (f : List Bool → Nat) :
    mixFlags c r n f = mixFlags 1 1 n
      (fun bs => c^(bs.count false) * r^(bs.count true) * f bs) := by
  induction n generalizing f with
  | zero => simp [mixFlags]
  | succ n ih =>
    rw [mixFlags, mixFlags, ih, ih]
    simp only [Nat.one_mul, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false),
      List.count_cons_of_ne (by decide : false ≠ true), Nat.pow_succ]
    rw [← scale, ← scale]
    simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]

private theorem counts (bs : List Bool) :
    bs.count false + bs.count true = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp <;> omega

private theorem select (xs : List Nat) (h : xs.Nodup) (w : Nat → Nat) (j d : Nat) :
    (xs.map (fun k => w k * (if j = k then d else 0))).sum =
    if j ∈ xs then w j * d else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.sum_cons, ih ht]
    by_cases hj : j = x
    · simp [hj, hx]
    · simp [hj]

/-- Every k-subset of transition dates gets the same weight. -/
theorem expand (c r n : Nat) (f : List Bool → Nat) :
    mixFlags c r n f = ((List.range (n+1)).map
      (fun k => c^(n-k) * r^k * slice n k f)).sum := by
  let w := fun k => c^(n-k) * r^k
  let μ : Law Nat := ⟨List.range (n+1), w⟩
  change _ = μ.total (fun k => slice n k f)
  unfold slice
  rw [← swap, weighted c r]
  apply congr
  intro bs hb
  change _ = ((List.range (n+1)).map
    (fun k => w k * (if bs.count true = k then f bs else 0))).sum
  have hc := counts bs
  have hm : bs.count true ∈ List.range (n+1) := List.mem_range.mpr (by omega)
  rw [select _ List.nodup_range, if_pos hm]
  unfold w
  rw [show n - bs.count true = bs.count false by omega]

end mixFlags

/-- Every nonempty slice inherits a strict pointwise comparison. -/
theorem slice.strict (n k : Nat) {f g : List Bool → Nat} (hk : k ≤ n)
    (h : ∀ bs, bs.length = n → bs.count true = k → f bs < g bs) :
    slice n k f < slice n k g := by
  let w := List.replicate k true ++ List.replicate (n-k) false
  have len : w.length = n := by simp [w]; omega
  have count : w.count true = k := by simp [w, List.count_replicate]
  unfold slice
  rw [← len]
  apply mixFlags.strict w
  · intro bs hb
    split
    · exact Nat.le_of_lt (h bs (hb.trans len) (by assumption))
    · exact Nat.le_refl _
  · simpa only [count, if_true] using h w len count

/-- Number of k-subsets of n dates, characterized below by Pascal's
recursion. -/
def placements (n k : Nat) := slice n k (fun _ => 1)

namespace slice

theorem cons (n k : Nat) (f : List Bool → Nat) :
    slice (n+1) (k+1) f = slice n (k+1) (fun bs => f (false :: bs)) +
      slice n k (fun bs => f (true :: bs)) := by
  simp [slice, mixFlags]

private theorem zero_cost (n k : Nat) : slice n k (fun _ => 0) = 0 := by
  have h := mixFlags.scale 1 1 n 0 (fun _ => 1)
  simpa [slice] using h

theorem no_redraw (n : Nat) (f : List Bool → Nat) :
    slice n 0 f = f (List.replicate n false) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun bs => f (false :: bs))
    have hz := zero_cost n 0
    simp [slice, mixFlags, List.replicate_succ] at h hz ⊢
    rw [hz, Nat.add_zero]
    exact h

theorem first (n k : Nat) :
    slice (n+1) (k+1) (fun bs => (bs.headD false).toNat) = placements n k := by
  rw [cons]
  simp only [List.headD_cons, Bool.toNat_false, Bool.toNat_true, zero_cost, Nat.zero_add]
  rfl

end slice

theorem placements_zero (n : Nat) : placements n 0 = 1 := slice.no_redraw n _

theorem placements_succ (n k : Nat) :
    placements (n+1) (k+1) = placements n (k+1) + placements n k := slice.cons n k _

theorem placements_scale (n k : Nat) :
    (n+1) * placements n k = (k+1) * placements (n+1) (k+1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [placements_succ, show placements 0 (k+1) = 0 by rfl,
        show placements 0 (k+1+1) = 0 by rfl]
      simp
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      rw [placements_succ (n+1) 0, placements_zero]
      rw [placements_zero] at h
      simp at h ⊢
      omega
    | succ k =>
      calc
        _ = ((n+1) * placements n (k+1) + (n+1) * placements n k) +
            placements (n+1) (k+1) := by
          rw [Nat.succ_mul, ← Nat.mul_add, ← placements_succ]
        _ = _ := by
          rw [ih (k+1), ih k, placements_succ (n+1) (k+1), Nat.mul_add,
            Nat.succ_mul (k+1) (placements (n+1) (k+1)), Nat.add_assoc]

/-- Each later date is a redraw on exactly the same number of words as
the first date. This identity sums the later contributions. -/
theorem slice.later (n k : Nat) :
    slice (n+1) (k+1) (fun bs => bs.tail.count true) = n * placements n k := by
  apply Nat.add_right_cancel (m := placements n k)
  rw [← Nat.succ_mul, placements_scale, ← slice.first n k]
  unfold placements slice
  rw [← mixFlags.add, ← mixFlags.scale]
  apply mixFlags.congr
  intro bs _
  cases bs with
  | nil => simp
  | cons b bs =>
    split
    · rename_i h
      rw [flag_count] at h
      simpa using h
    · simp

theorem placements_pos {n k : Nat} (h : k ≤ n) : 0 < placements n k := by
  rw [← slice.zero_cost n k]
  exact slice.strict n k h (fun _ _ _ => Nat.zero_lt_one)

namespace slice

theorem add (n k : Nat) (f g : List Bool → Nat) :
    slice n k (fun bs => f bs + g bs) = slice n k f + slice n k g := by
  unfold slice
  rw [← mixFlags.add]
  apply mixFlags.congr
  intro bs _
  split <;> simp

theorem scale (n k d : Nat) (f : List Bool → Nat) :
    slice n k (fun bs => f bs * d) = slice n k f * d := by
  unfold slice
  rw [Nat.mul_comm _ d, ← mixFlags.scale]
  apply mixFlags.congr
  intro bs _
  split <;> simp [Nat.mul_comm]

theorem constant (n k d : Nat) :
    slice n k (fun _ => d) = placements n k * d := by
  simpa [placements] using scale n k d (fun _ => 1)

theorem mono (n k : Nat) {f g : List Bool → Nat}
    (h : ∀ bs, bs.length = n → bs.count true = k → f bs ≤ g bs) :
    slice n k f ≤ slice n k g := by
  unfold slice
  apply mixFlags.mono
  intro bs hb
  split
  · exact h bs hb (by assumption)
  · exact Nat.le_refl _

/-- The entering flag earns J and the remaining n flags earn δ each.
Apply the pointwise estimate only to words in this particular slice.
The multiplier d allows integer scaling for the conditional mask laws. -/
theorem compare (n k I J δ d : Nat) {f g : List Bool → Nat}
    (h : ∀ bs, bs.length = n+1 → bs.count true = k+1 →
      f bs + (bs.tail.count true * δ + (bs.headD false).toNat * J) * d ≤ g bs + I*d) :
    slice (n+1) (k+1) f + (n*δ + J) * placements n k * d ≤
    slice (n+1) (k+1) g + I * placements (n+1) (k+1) * d := by
  have comp := mono _ _ h
  rw [add, scale, add, scale, scale, first, later, add, constant] at comp
  simpa only [Nat.add_mul, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using comp

theorem compare_strict (n k I J δ d : Nat) {f g : List Bool → Nat}
    (h : ∀ bs, bs.length = n+1 → bs.count true = k+1 →
      f bs + (bs.tail.count true * δ + (bs.headD false).toNat * J) * d ≤ g bs + I*d)
    (hk : k ≤ n) (hd : 0 < d) (gap : (n+1)*I < (k+1)*(n*δ + J)) :
    slice (n+1) (k+1) f < slice (n+1) (k+1) g := by
  have credit : I * placements (n+1) (k+1) < (n*δ + J) * placements n k := by
    apply Nat.lt_of_mul_lt_mul_left (a := k+1)
    rw [Nat.mul_left_comm (k+1) I, ← placements_scale, ← Nat.mul_assoc I,
      Nat.mul_comm I (n+1), ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right gap (placements_pos hk)
  have gain := Nat.mul_lt_mul_of_pos_right credit hd
  exact Nat.lt_of_add_lt_add_right (Nat.lt_of_lt_of_le (Nat.add_lt_add_left gain _)
    (compare n k I J δ d h))

end slice

end Routing.Renewal

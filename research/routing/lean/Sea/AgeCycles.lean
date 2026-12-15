import Std

/-!
# Finite walks and a common cycle mean

A vertex can encode every mask's state. One edge then applies the same
action in all coordinates. Integer weights allow a common denominator.
The list in a walk records the sources of its edges, in order.
-/
namespace Routing.AgeCycles

variable {V : Type} {E : V → V → Int → Prop}
variable {x y z : V} {xs ys : List V} {a b p q B : Int}

inductive Walk (E : V → V → Int → Prop) : V → V → List V → Int → Prop where
  | nil (x) : Walk E x x [] 0
  | step {x y z xs a b} : E x y a → Walk E y z xs b → Walk E x z (x :: xs) (a + b)

theorem join (u : Walk E x y xs a) (v : Walk E y z ys b) :
    Walk E x z (xs ++ ys) (a + b) := by
  induction u with
  | nil => simpa using v
  | step e _ ih =>
    rw [List.cons_append, Int.add_assoc]
    exact .step e (ih v)

/-- Split at a specified vertex, possibly at the very end. -/
theorem splitAtVertex (u : Walk E x z xs a) (h : y ∈ xs ++ [z]) :
    ∃ ls rs c d, xs = ls ++ rs ∧ a = c + d ∧ Walk E x y ls c ∧ Walk E y z rs d := by
  induction u with
  | nil x =>
    simp only [List.nil_append, List.mem_singleton] at h
    subst y
    exact ⟨[], [], 0, 0, rfl, rfl, .nil x, .nil x⟩
  | @step x t z xs a b e v ih =>
    rw [List.cons_append, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], _, 0, _, rfl, (Int.zero_add _).symm, .nil _, .step e v⟩
    obtain ⟨ls, rs, c, d, rfl, rfl, left, right⟩ := ih h
    exact ⟨_ :: ls, rs, a+c, d, rfl, (Int.add_assoc _ _ _).symm, .step e left, right⟩

theorem splitAtTime (u : Walk E x z xs a) (k : Nat) (h : k ≤ xs.length) :
    ∃ y ls rs c d, xs = ls ++ rs ∧ ls.length = k ∧ a = c+d ∧
        Walk E x y ls c ∧ Walk E y z rs d := by
  induction u generalizing k with
  | nil x =>
    have : k = 0 := Nat.eq_zero_of_le_zero h
    subst k
    exact ⟨x, [], [], 0, 0, rfl, rfl, rfl, .nil x, .nil x⟩
  | @step x t z xs a b e v ih =>
    cases k with
    | zero => exact ⟨_, [], _, 0, _, rfl, rfl, (Int.zero_add _).symm, .nil _, .step e v⟩
    | succ k =>
      obtain ⟨y, ls, rs, c, d, rfl, hl, rfl, left, right⟩ := ih k (Nat.le_of_succ_le_succ h)
      exact ⟨y, _ :: ls, rs, a+c, d, rfl, congrArg Nat.succ hl,
        (Int.add_assoc _ _ _).symm, .step e left, right⟩

theorem countDistinct (pool : List V) (uniq : xs.Nodup)
    (inside : ∀ t ∈ xs, t ∈ pool) : xs.length ≤ pool.length := by
  classical
  induction xs generalizing pool with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp uniq
    have mem := inside t (by simp)
    have small := ih (pool.erase t) tail (by
      intro s hs
      have hne : s ≠ t := fun eq => fresh (eq ▸ hs)
      exact (List.mem_erase_of_ne hne).mpr (inside s (by simp [hs])))
    have := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at small
    rw [List.length_cons]
    omega

/-- Only positive lengths through N need testing. -/
def Ceiling (E : V → V → Int → Prop) (N : Nat) (p q : Int) : Prop :=
  ∀ ⦃x xs a⦄, Walk E x x xs a → 0 < xs.length → xs.length ≤ N → q*a ≤ p*xs.length

variable {pool : List V}

/-- Erase closed pieces from the back. The adjusted reward never decreases. -/
theorem erase (cover : ∀ t, t ∈ pool) (cap : Ceiling E pool.length p q)
    (u : Walk E x z xs a) :
    ∃ ys b, Walk E x z ys b ∧ (ys ++ [z]).Nodup ∧
      q*a - p*xs.length ≤ q*b - p*ys.length := by
  classical
  induction u with
  | nil x => exact ⟨[], 0, .nil x, by simp, Int.le_refl _⟩
  | @step x t z xs a b e _ ih =>
    obtain ⟨ys, c, v, uniq, improve⟩ := ih
    by_cases mem : x ∈ ys ++ [z]
    · obtain ⟨ls, rs, d, f, rfl, rfl, left, right⟩ := splitAtVertex v mem
      have size := countDistinct pool uniq (fun s _ => cover s)
      simp only [List.length_append, List.length_cons, List.length_nil] at size
      have lose := cap (.step e left) (Nat.succ_pos _) (by rw [List.length_cons]; omega)
      have rest := List.Nodup.sublist (List.sublist_append_right ls (rs ++ [z]))
        (by simpa only [List.append_assoc] using uniq)
      refine ⟨_, _, right, rest, ?_⟩
      simp only [List.length_cons, List.length_append, Int.natCast_add, Int.ofNat_one,
        Int.mul_add, Int.mul_one] at lose improve ⊢
      omega
    · refine ⟨_, _, .step e v, ?_, ?_⟩
      · rw [List.cons_append, List.nodup_cons]
        exact ⟨mem, uniq⟩
      simp only [List.length_cons, Int.natCast_add, Int.ofNat_one, Int.mul_add, Int.mul_one]
      omega

theorem edgeSum (bound : ∀ ⦃s t w⦄, E s t w → q*w ≤ p+B)
    (u : Walk E x z xs a) :
    q*a - p*xs.length ≤ B*xs.length := by
  induction u with
  | nil => simp
  | step e _ ih =>
    have := bound e
    simp only [List.length_cons, Int.natCast_add, Int.ofNat_one, Int.mul_add, Int.mul_one]
    omega

/-- Finite-horizon bound, including arbitrary starting and ending vertices. -/
theorem upper (cover : ∀ t, t ∈ pool) (cap : Ceiling E pool.length p q)
    (pos : 0 ≤ B) (bound : ∀ ⦃s t w⦄, E s t w → q*w ≤ p+B)
    (u : Walk E x z xs a) :
    q*a ≤ p*xs.length + B*↑(pool.length - 1) := by
  obtain ⟨ys, b, v, uniq, improve⟩ := erase cover cap u
  have size := countDistinct pool uniq (fun s _ => cover s)
  rw [List.length_append, List.length_singleton] at size
  have h : (ys.length : Int) ≤ ↑(pool.length - 1) := by omega
  have := Int.mul_le_mul_of_nonneg_left h pos
  have := edgeSum bound v
  omega

/-- A tight closed walk pays for its prefix by bounding the return trip. -/
theorem tightPrefix (cover : ∀ t, t ∈ pool) (cap : Ceiling E pool.length p q)
    (pos : 0 ≤ B) (bound : ∀ ⦃s t w⦄, E s t w → q*w ≤ p+B)
    (back : Walk E y x ys b)
    (tight : q*(a+b) = p*↑(xs.length + ys.length)) :
    p*xs.length ≤ q*a + B*↑(pool.length - 1) := by
  have := upper cover cap pos bound back
  rw [Int.mul_add, Int.natCast_add, Int.mul_add] at tight
  omega

theorem copies (u : Walk E x x xs a) (length : 0 < xs.length)
    (tight : q*a = p*xs.length) (m : Nat) :
    ∃ b, Walk E x x (List.replicate m xs).flatten b ∧
      m ≤ (List.replicate m xs).flatten.length ∧
      q*b = p*(List.replicate m xs).flatten.length := by
  induction m with
  | zero => exact ⟨0, .nil _, Nat.le_refl _, by simp⟩
  | succ m ih =>
    obtain ⟨b, v, size, eq⟩ := ih
    rw [List.replicate_succ, List.flatten_cons, List.length_append]
    exact ⟨_, join u v, by omega, by rw [Int.mul_add, Int.natCast_add, Int.mul_add, tight, eq]⟩

/-- Start at the chosen cycle base and take exactly k steps, including k = 0. -/
theorem lower (cover : ∀ t, t ∈ pool) (cap : Ceiling E pool.length p q)
    (pos : 0 ≤ B) (bound : ∀ ⦃s t w⦄, E s t w → q*w ≤ p+B)
    (u : Walk E x x xs a) (length : 0 < xs.length)
    (tight : q*a = p*xs.length) (k : Nat) :
    ∃ y ls c, Walk E x y ls c ∧ ls.length = k ∧
      ls = (List.replicate k xs).flatten.take k ∧
      p*k ≤ q*c + B*↑(pool.length - 1) := by
  obtain ⟨_, v, size, eq⟩ := copies u length tight k
  obtain ⟨y, ls, rs, c, d, pieces, hl, rfl, left, right⟩ := splitAtTime v k size
  rw [pieces, List.length_append] at eq
  refine ⟨_, _, _, left, hl, ?_, ?_⟩
  · rw [pieces, ← hl, List.take_left]
  · rw [← hl]
    exact tightPrefix cover cap pos bound right eq

/-- A reduced walk returning to its start has no edges. -/
theorem closed (cover : ∀ t, t ∈ pool) (cap : Ceiling E pool.length p q)
    (u : Walk E x x xs a) : q*a ≤ p*xs.length := by
  obtain ⟨ys, b, v, uniq, improve⟩ := erase cover cap u
  cases v with
  | nil => simp at improve; omega
  | step => simp at uniq

/-- Maximize a bounded integer objective without a lower bound. -/
theorem bestInt {P : Int → Prop} (limit : ∀ w, P w → w ≤ B) (some : ∃ w, P w) :
    ∃ w, P w ∧ ∀ t, P t → t ≤ w := by
  classical
  obtain ⟨w, hw⟩ := some
  suffices ∀ n : Nat, ∀ v, P v → B - v ≤ n → ∃ w, P w ∧ ∀ t, P t → t ≤ w from
    this (B-w).toNat w hw (by omega)
  intro n
  induction n with
  | zero =>
    intro v hv gap
    exact ⟨v, hv, fun t ht => by have := limit t ht; omega⟩
  | succ n ih =>
    intro v hv gap
    by_cases better : ∃ t, P t ∧ v < t
    · obtain ⟨t, ht, hvt⟩ := better
      exact ih t ht (by omega)
    exact ⟨v, hv, fun t ht => Int.le_of_not_gt fun h => better ⟨t, ht, h⟩⟩

theorem meanTrans {m k n : Nat} {r s t : Int} (mid : 0 < k)
    (left : ↑k*r ≤ s*↑m) (right : ↑n*s ≤ t*↑k) : ↑n*r ≤ t*↑m := by
  have lo := Int.mul_le_mul_of_nonneg_left left (show (0:Int) ≤ n by omega)
  have hi := Int.mul_le_mul_of_nonneg_right right (show (0:Int) ≤ m by omega)
  rw [Int.mul_left_comm, ← Int.mul_assoc (↑n) s] at lo
  rw [Int.mul_comm t, Int.mul_assoc (↑k) t] at hi
  exact Int.le_of_mul_le_mul_left (Int.le_trans lo hi) (by omega)

/-- At each eligible length, keep only the best total. Compare lengths
by cross multiplication to avoid rounding the mean. -/
theorem bestRatio {P : Nat → Int → Prop} (pos : ∀ n w, P n w → 0 < n)
    (limits : ∀ n, ∃ R, ∀ w, P n w → w ≤ R) (N : Nat) :
    (∃ m w, P m w ∧ m ≤ N) →
    ∃ m w, P m w ∧ m ≤ N ∧ ∀ k t, P k t → k ≤ N → ↑m*t ≤ w*↑k := by
  classical
  induction N with
  | zero =>
    rintro ⟨m, w, hw, hm⟩
    have := pos m w hw
    omega
  | succ N ih =>
    intro witness
    by_cases last : ∃ w, P (N+1) w
    · obtain ⟨R, hr⟩ := limits (N+1)
      obtain ⟨v, hv, highest⟩ := bestInt hr last
      have top (t : Int) (ht : P (N+1) t) : ↑(N+1)*t ≤ v*↑(N+1) := by
        rw [Int.mul_comm v]
        exact Int.mul_le_mul_of_nonneg_left (highest t ht) (by omega)
      by_cases prev : ∃ m w, P m w ∧ m ≤ N
      · obtain ⟨m, w, hw, hm, wins⟩ := ih prev
        by_cases old : ↑m*v ≤ w*↑(N+1)
        · refine ⟨m, w, hw, Nat.le_succ_of_le hm, ?_⟩
          intro k t ht hk
          by_cases h : k ≤ N
          · exact wins k t ht h
          have eq : k = N+1 := by omega
          subst k
          exact meanTrans (Nat.succ_pos N) (top t ht) old
        refine ⟨N+1, v, hv, Nat.le_refl _, ?_⟩
        intro k t ht hk
        by_cases h : k ≤ N
        · have cross : ↑(N+1)*w ≤ v*↑m := by
            rw [Int.mul_comm _ w, Int.mul_comm v]
            omega
          exact meanTrans (pos m w hw) (wins k t ht h) cross
        have eq : k = N+1 := by omega
        subst k
        exact top t ht
      refine ⟨N+1, v, hv, Nat.le_refl _, ?_⟩
      intro k t ht hk
      have hn : ¬k ≤ N := fun h => prev ⟨k, t, ht, h⟩
      have eq : k = N+1 := by omega
      subst k
      exact top t ht
    have cut (k : Nat) (t : Int) (ht : P k t) (hk : k ≤ N+1) : k ≤ N := by
      have hn : k ≠ N+1 := fun e => last ⟨t, e ▸ ht⟩
      omega
    obtain ⟨k, t, ht, hk⟩ := witness
    obtain ⟨m, w, hw, hm, wins⟩ := ih ⟨k, t, ht, cut k t ht hk⟩
    exact ⟨m, w, hw, Nat.le_succ_of_le hm, fun i a ha hi => wins i a ha (cut i a ha hi)⟩

/-- Any run of N steps yields a nonempty short loop. Otherwise each step
could count as one unit of excess in the upper bound. -/
theorem shortLoop (cover : ∀ t, t ∈ pool) (u : Walk E x z xs a)
    (long : pool.length ≤ xs.length) :
    ∃ t ys b, Walk E t t ys b ∧ 0 < ys.length ∧ ys.length ≤ pool.length := by
  classical
  apply Classical.byContradiction
  intro none
  have cap : Ceiling E pool.length (-1) 0 :=
    fun t ys b v pos len => False.elim (none ⟨t, ys, b, v, pos, len⟩)
  have h := upper cover cap (show (0:Int) ≤ 1 by omega) (by intros; simp) u
  have := List.length_pos_of_mem (cover x)
  simp at h
  omega

/-- A graph with one outgoing choice per vertex admits arbitrarily long runs. -/
theorem run (next : ∀ s, ∃ t w, E s t w) (x : V) (n : Nat) :
    ∃ z xs a, Walk E x z xs a ∧ xs.length = n := by
  induction n generalizing x with
  | zero => exact ⟨_, _, _, .nil x, rfl⟩
  | succ n ih =>
    obtain ⟨y, w, e⟩ := next x
    obtain ⟨_, _, _, v, len⟩ := ih y
    exact ⟨_, _, _, .step e v, congrArg Nat.succ len⟩

/-- A nonempty finite graph without dead ends and with integer edge rewards
bounded above has a maximum mean, attained in at most N edges. -/
theorem maximum (cover : ∀ t, t ∈ pool) (next : ∀ s, ∃ t w, E s t w)
    (limit : ∀ ⦃s t w⦄, E s t w → w ≤ B) (start : V) :
    ∃ x xs a, Walk E x x xs a ∧ 0 < xs.length ∧ xs.length ≤ pool.length ∧
      Ceiling E pool.length a xs.length := by
  let P (n : Nat) (w : Int) := 0 < n ∧ ∃ s ys, Walk E s s ys w ∧ ys.length = n
  have limits : ∀ n, ∃ R, ∀ w, P n w → w ≤ R := by
    intro n
    refine ⟨B*n, ?_⟩
    rintro w ⟨_, s, ys, v, rfl⟩
    have h := edgeSum (q := 1) (p := 0) (B := B)
      (fun _ _ _ e => by simpa using limit e) v
    simpa using h
  obtain ⟨_, _, _, u, len⟩ := run next start pool.length
  obtain ⟨t, ys, b, v, pos, size⟩ := shortLoop cover u (Nat.le_of_eq len.symm)
  have some : ∃ n w, P n w ∧ n ≤ pool.length := ⟨_, _, ⟨pos, t, ys, v, rfl⟩, size⟩
  obtain ⟨_, a, ⟨hp, x, xs, path, rfl⟩, hl, wins⟩ :=
    bestRatio (P := P) (fun _ _ h => h.1) limits pool.length some
  exact ⟨x, xs, a, path, hp, hl,
    fun s rs d loop h k => wins _ d ⟨h, s, rs, loop, rfl⟩ k⟩

/-- For delivery rewards in [0,B], one cycle of mean a / xs.length
bounds every horizon in both directions with additive error (N−1)B.
The upper half is uniform in the start. The lower half starts on the cycle. -/
theorem finiteHorizon (cover : ∀ t, t ∈ pool) (next : ∀ s, ∃ t w, E s t w)
    (limit : ∀ ⦃s t w⦄, E s t w → 0 ≤ w ∧ w ≤ B) (start : V) :
    ∃ x xs a, Walk E x x xs a ∧ 0 < xs.length ∧ xs.length ≤ pool.length ∧
      (∀ ⦃t ys d⦄, Walk E t t ys d → ↑xs.length*d ≤ a*↑ys.length) ∧
      (∀ ⦃s t ys d⦄, Walk E s t ys d →
        ↑xs.length*d ≤ a*↑ys.length + ↑xs.length*B*↑(pool.length-1)) ∧
      (∀ k : Nat, ∃ t ys d, Walk E x t ys d ∧ ys.length = k ∧
        ys = (List.replicate k xs).flatten.take k ∧
        a*↑k ≤ ↑xs.length*d + ↑xs.length*B*↑(pool.length-1)) := by
  obtain ⟨x, xs, a, u, hp, hl, cap⟩ :=
    maximum cover next (fun _ _ _ e => (limit e).2) start
  have ha : 0 ≤ a := by
    have h := edgeSum (q := -1) (p := 0) (B := 0)
      (fun _ _ _ e => by simpa using (limit e).1) u
    simpa using h
  obtain ⟨_, _, e⟩ := next start
  have hb := Int.le_trans (limit e).1 (limit e).2
  have hq : (0:Int) ≤ xs.length := by omega
  have pos := Int.mul_nonneg hq hb
  have bound : ∀ ⦃s t w⦄, E s t w → ↑xs.length*w ≤ a+↑xs.length*B := by
    intro s t w h
    have := Int.mul_le_mul_of_nonneg_left (limit h).2 hq
    omega
  exact ⟨x, xs, a, u, hp, hl, fun _ _ _ v => closed cover cap v,
    fun _ _ _ _ v => upper cover cap pos bound v,
    lower cover cap pos bound u hp (Int.mul_comm _ _)⟩

end Routing.AgeCycles

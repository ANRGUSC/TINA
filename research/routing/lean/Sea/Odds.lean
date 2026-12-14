import Sea.RenewalFlags

/-!
# Strict comparison of cost differences at two redraw odds

With N dates and odds x / D, multiply the polynomial in the odds by D^N.
A single denominator D serves both evaluation points, so this is the same
positive rescaling at both points. Differences of natural numbers are
compared by cross addition to keep negative gaps exact.
-/

namespace Routing.Odds

open Decision Renewal

variable {A B : Type}

abbrev Row := Nat → Nat

def eval (N D x : Nat) (f : Row) : Nat :=
  ((List.range (N+1)).map (fun k => D^(N-k) * x^k * f k)).sum

/-- Only nonconstant coefficients must have a positive gap. -/
def Positive (N : Nat) (G R : Row) : Prop :=
  ∀ k, 0 < k → k ≤ N → G k < R k

private theorem product {a b u v : Nat} (h : a < b) (h' : u < v) :
    a * v + b * u < b * v + a * u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have hd := Nat.mul_le_mul_left d (Nat.le_of_lt h')
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem sum_strict (xs : List Nat) (a b u v : Row)
    (weak : ∀ k, k ∈ xs → a k + b k ≤ u k + v k)
    (strong : ∃ k, k ∈ xs ∧ a k + b k < u k + v k) :
    (xs.map a).sum + (xs.map b).sum < (xs.map u).sum + (xs.map v).sum := by
  let μ : Law Nat := ⟨xs, fun _ => 1⟩
  have le := μ.total_le (fun k h => weak k h.1)
  have ne : μ.total (fun k => a k + b k) ≠ μ.total (fun k => u k + v k) := by
    intro he
    obtain ⟨k, hk, lt⟩ := strong
    exact Nat.ne_of_lt lt ((μ.total_eq_iff (fun j h => weak j h.1)).mp he.symm k
      ⟨hk, Nat.zero_lt_one⟩).symm
  have lt := Nat.lt_of_le_of_ne le ne
  rw [Law.total_add, Law.total_add] at lt
  simpa only [μ, Law.total, Nat.one_mul] using lt

/-- For fixed rows the scaled difference R minus G is strictly increasing
in the numerator of the odds. Its constant coefficient can have either sign. -/
theorem increasing (N D x y : Nat) (G R : Row)
    (hN : 0 < N) (hD : 0 < D) (hxy : x < y) (h : Positive N G R) :
    eval N D x R + eval N D y G < eval N D y R + eval N D x G := by
  have term (k : Nat) (hk : 0 < k) (hu : k ≤ N) :
      D^(N-k) * x^k * R k + D^(N-k) * y^k * G k <
      D^(N-k) * y^k * R k + D^(N-k) * x^k * G k :=
    product (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left hxy (Nat.ne_of_gt hk)) (Nat.pow_pos hD)) (h k hk hu)
  apply sum_strict
  · intro k hk
    cases Nat.eq_zero_or_pos k with
    | inl he => simp [he]
    | inr hp => exact Nat.le_of_lt (term k hp (Nat.le_of_lt_succ (List.mem_range.mp hk)))
  · exact ⟨1, List.mem_range.mpr (by omega), term 1 Nat.zero_lt_one hN⟩

/-- Compare two possibly different policies. If a costs no more than b
in the difference at x, it suffices to check the coefficients of b.
In particular one may take minimizing policies at x and y respectively. -/
theorem envelope (N D x y : Nat) (G R : A → Row) (a b : A)
    (hN : 0 < N) (hD : 0 < D) (hxy : x < y) (h : Positive N (G b) (R b))
    (hab : eval N D x (R a) + eval N D x (G b) ≤ eval N D x (R b) + eval N D x (G a)) :
    eval N D x (R a) + eval N D y (G b) < eval N D y (R b) + eval N D x (G a) := by
  have rise := increasing N D x y _ _ hN hD hxy h
  omega

/-- The two systems may also optimize separately. Compare the remote
winner at y against the local winner at x. Only this crossed pair needs
the coefficient condition. -/
theorem two_minima (N D x y : Nat) (G : B → Row) (R : A → Row) (gx gy : B) (rx ry : A)
    (hN : 0 < N) (hD : 0 < D) (hxy : x < y) (h : Positive N (G gx) (R ry))
    (hr : eval N D x (R rx) ≤ eval N D x (R ry))
    (hg : eval N D y (G gy) ≤ eval N D y (G gx)) :
    eval N D x (R rx) + eval N D y (G gy) < eval N D y (R ry) + eval N D x (G gx) :=
  Nat.lt_of_le_of_lt (Nat.add_le_add hr hg) (increasing N D x y _ _ hN hD hxy h)

/-- Choose the lowest signed difference from a nonempty list. The same
policy is used for every coefficient of a row. -/
def pick (N D x : Nat) (G R : A → Row) (a : A) : List A → A
  | [] => a
  | b :: bs =>
    let z := pick N D x G R a bs
    if eval N D x (R b) + eval N D x (G z) ≤ eval N D x (R z) + eval N D x (G b)
    then b else z

theorem pick_mem (N D x : Nat) (G R : A → Row) (a : A) (as : List A) :
    pick N D x G R a as ∈ a :: as := by
  induction as with
  | nil => exact List.mem_cons_self ..
  | cons b bs ih =>
    rw [pick]
    split
    · simp
    · simp only [List.mem_cons] at ih ⊢
      exact ih.imp_right Or.inr

theorem pick_le (N D x : Nat) (G R : A → Row) (a : A) (as : List A)
    (b : A) (hb : b ∈ a :: as) :
    eval N D x (R (pick N D x G R a as)) + eval N D x (G b) ≤
    eval N D x (R b) + eval N D x (G (pick N D x G R a as)) := by
  induction as with
  | nil => simp [List.mem_singleton.mp hb, pick]
  | cons z zs ih =>
    have h : b = z ∨ b ∈ a :: zs := by
      simp only [List.mem_cons] at hb ⊢
      exact or_left_comm.mp hb
    rw [pick]
    rcases h with rfl | hm
    · split <;> omega
    · have := ih hm
      split <;> omega

/-- The minimum of the signed gaps over any finite nonempty list is
strictly increasing even if the minimizing row changes. -/
theorem finite_envelope (N D x y : Nat) (G R : A → Row) (a : A) (as : List A)
    (hN : 0 < N) (hD : 0 < D) (hxy : x < y)
    (h : ∀ b, b ∈ a :: as → Positive N (G b) (R b)) :
    let u := pick N D x G R a as
    let v := pick N D y G R a as
    eval N D x (R u) + eval N D y (G v) < eval N D y (R v) + eval N D x (G u) := by
  have hv := pick_mem N D y G R a as
  exact envelope N D x y G R _ _ hN hD hxy (h _ hv) (pick_le N D x G R a as _ hv)

/-- Separate nonnegative objectives admit minima even on infinite
nonempty action types since the objective here takes integer values. -/
noncomputable def best [Nonempty A] (N D x : Nat) (F : A → Row) : Nat :=
  least (fun a => eval N D x (F a))

theorem minimum [Nonempty A] [Nonempty B] (N D x y : Nat) (G : B → Row) (R : A → Row)
    (hN : 0 < N) (hD : 0 < D) (hxy : x < y)
    (h : ∀ a b, Positive N (G b) (R a)) :
    best N D x R + best N D y G < best N D y R + best N D x G := by
  let ry := argmin (fun a => eval N D y (R a))
  let gx := argmin (fun b => eval N D x (G b))
  have hr := least_le (fun a => eval N D x (R a)) ry
  have hg := least_le (fun b => eval N D y (G b)) gx
  exact Nat.lt_of_le_of_lt (Nat.add_le_add hr hg)
    (increasing N D x y _ _ hN hD hxy (h ry gx))

theorem fixed_minimum [Nonempty A] (N D x y : Nat) (G : Row) (R : A → Row)
    (hN : 0 < N) (hD : 0 < D) (hxy : x < y)
    (h : ∀ a, Positive N G (R a)) :
    best N D x R + eval N D y G < best N D y R + eval N D x G :=
  minimum N D x y (fun _ : Unit => G) R hN hD hxy (fun a _ => h a)

/-! ## From conditional mask sums to odds -/

abbrev Statistic := List Bool → Nat

def coefficients (N : Nat) (f : Statistic) : Row := fun k => slice N k f

theorem eval_coefficients (N D x : Nat) (f : Statistic) :
    eval N D x (coefficients N f) = mixFlags D x N f :=
  (mixFlags.expand D x N f).symm

theorem positive_of_words (N : Nat) (G R : Statistic)
    (h : ∀ bs, bs.length = N → 0 < bs.count true → G bs < R bs) :
    Positive N (coefficients N G) (coefficients N R) :=
  fun k hk hu => slice.strict N k hu (fun bs hb hc => h bs hb (hc.symm ▸ hk))

theorem flag_increasing (N D x y : Nat) (G R : Statistic)
    (hN : 0 < N) (hD : 0 < D) (hxy : x < y)
    (h : ∀ bs, bs.length = N → 0 < bs.count true → G bs < R bs) :
    mixFlags D x N R + mixFlags D y N G < mixFlags D y N R + mixFlags D x N G := by
  simpa only [eval_coefficients] using
    increasing N D x y _ _ hN hD hxy (positive_of_words N G R h)

theorem flag_envelope (N D x y : Nat) (G R : A → Statistic) (a b : A)
    (hN : 0 < N) (hD : 0 < D) (hxy : x < y)
    (h : ∀ bs, bs.length = N → 0 < bs.count true → G b bs < R b bs)
    (hab : mixFlags D x N (R a) + mixFlags D x N (G b) ≤
      mixFlags D x N (R b) + mixFlags D x N (G a)) :
    mixFlags D x N (R a) + mixFlags D y N (G b) <
      mixFlags D y N (R b) + mixFlags D x N (G a) := by
  have rise := flag_increasing N D x y _ _ hN hD hxy h
  omega

/-- A single common benchmark, with the minimum taken on each whole
weighted objective. No choice of a minimizing policy is needed as input. -/
theorem flag_minimum [Nonempty A] (N D x y : Nat) (G : Statistic) (R : A → Statistic)
    (hN : 0 < N) (hD : 0 < D) (hxy : x < y)
    (h : ∀ a bs, bs.length = N → 0 < bs.count true → G bs < R a bs) :
    least (fun a => mixFlags D x N (R a)) + mixFlags D y N G <
    least (fun a => mixFlags D y N (R a)) + mixFlags D x N G := by
  simpa only [best, eval_coefficients] using
    fixed_minimum N D x y (coefficients N G) (fun a => coefficients N (R a))
      hN hD hxy (fun a => positive_of_words N G (R a) (h a))

/-- Prepend the entering flag to the later flag word. The two initial
cases can have different first choices and policies. These choices are
fixed across the two evaluations of the odds. -/
def withEntry {S M : Type} (cost : List Bool → (M → A) → Policy S A M → Nat)
    (α : Bool → M → A) (π : Bool → Policy S A M) (bs : List Bool) : Nat :=
  cost bs.tail (α (bs.headD false)) (π (bs.headD false))

/-- Direct composition of the one-epoch certificate, the conditional
comparison for each nonfrozen word and the strict odds inequality. -/
theorem entry_increasing {S M : Type} {P : Process S A M} {V : S → Nat} {δ I : Nat}
    (K : Certificate P V δ I) (n D x y : Nat) (α : Bool → M → A) (π : Bool → Policy S A M)
    (J : Nat) (hblind : P.law.total (fun m =>
      P.firstG (α true m) m + V (P.start (α true m) m)) + J ≤
      P.law.total (fun m => P.firstR (α true m) m) + I)
    (hW : 0 < P.law.mass) (hδ : I < δ) (hJ : I < J) (hD : 0 < D) (hxy : x < y) :
    mixFlags D x (n+1) (withEntry P.flagsR α π) + mixFlags D y (n+1) (withEntry P.flagsG α π) <
    mixFlags D y (n+1) (withEntry P.flagsR α π) + mixFlags D x (n+1) (withEntry P.flagsG α π) := by
  apply flag_increasing (n+1) D x y _ _ (Nat.succ_pos _) hD hxy
  intro bs hb hk
  cases bs with
  | nil => simp at hb
  | cons b bs =>
    exact K.enter_strict b bs (α b) (π b) J (fun he => he.symm ▸ hblind) hW hδ hJ hk

/-! ## Different denominators -/

private theorem scale_sum (xs : List Nat) (d : Nat) (f : Row) :
    d * (xs.map f).sum = (xs.map fun k => d * f k).sum := by
  induction xs with
  | nil => simp
  | cons k xs ih => simp [ih, Nat.mul_add]

theorem eval_scale (N D x t : Nat) (f : Row) :
    eval N (t*D) (t*x) f = t^N * eval N D x f := by
  unfold eval
  rw [scale_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have hu : k ≤ N := Nat.le_of_lt_succ (List.mem_range.mp hk)
  have hp : t^N = t^(N-k) * t^k := by rw [← Nat.pow_add, Nat.sub_add_cancel hu]
  rw [Nat.mul_pow, Nat.mul_pow, hp]
  ac_rfl

theorem denominators (N D E x y : Nat) (G R : Row)
    (hN : 0 < N) (hD : 0 < D) (hE : 0 < E) (hxy : E*x < D*y)
    (h : Positive N G R) :
    E^N * eval N D x R + D^N * eval N E y G <
    D^N * eval N E y R + E^N * eval N D x G := by
  have hr := increasing N (E*D) (E*x) (D*y) G R hN (Nat.mul_pos hE hD) hxy h
  rw [eval_scale N D x E R, eval_scale N D x E G, Nat.mul_comm E D,
    eval_scale N E y D R, eval_scale N E y D G] at hr
  exact hr

/-- The same strict difference inequality for a common benchmark and an
optimized controller, after clearing two different denominators. -/
theorem flag_denominators [Nonempty A] (N D E x y : Nat) (G : Statistic)
    (R : A → Statistic) (hN : 0 < N) (hD : 0 < D) (hE : 0 < E) (hxy : E*x < D*y)
    (h : ∀ a bs, bs.length = N → 0 < bs.count true → G bs < R a bs) :
    E^N * least (fun a => mixFlags D x N (R a)) + D^N * mixFlags E y N G <
    D^N * least (fun a => mixFlags E y N (R a)) + E^N * mixFlags D x N G := by
  let b := argmin (fun a => mixFlags E y N (R a))
  have rise := denominators N D E x y _ _ hN hD hE hxy (positive_of_words N G (R b) (h b))
  simp only [eval_coefficients] at rise
  have opt := least_le (fun a => mixFlags D x N (R a)) b
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ opt) _) rise

/-- Once the benchmark does at least as well, it strictly improves on the
optimum at all larger finite redraw odds. -/
theorem flag_crossing [Nonempty A] (N D E x y : Nat) (G : Statistic)
    (R : A → Statistic) (hN : 0 < N) (hD : 0 < D) (hE : 0 < E) (hxy : E*x < D*y)
    (h : ∀ a bs, bs.length = N → 0 < bs.count true → G bs < R a bs)
    (hx : mixFlags D x N G ≤ least (fun a => mixFlags D x N (R a))) :
    mixFlags E y N G < least (fun a => mixFlags E y N (R a)) := by
  have rise := flag_denominators N D E x y G R hN hD hE hxy h
  have init := Nat.mul_le_mul_left (E^N) hx
  apply Nat.lt_of_mul_lt_mul_left (a := D^N)
  omega

theorem all_copy (N D : Nat) (f : Statistic) :
    mixFlags D 0 N f = D^N * f (List.replicate N false) := by
  induction N generalizing f with
  | zero => simp [mixFlags]
  | succ N ih =>
    simp only [mixFlags, Nat.zero_mul, Nat.add_zero, ih, Nat.pow_succ,
      List.replicate_succ]
    ac_rfl

theorem all_redraw (N x : Nat) (f : Statistic) :
    mixFlags 0 x N f = x^N * f (List.replicate N true) := by
  induction N generalizing f with
  | zero => simp [mixFlags]
  | succ N ih =>
    simp only [mixFlags, Nat.zero_mul, Nat.zero_add, ih, Nat.pow_succ,
      List.replicate_succ]
    ac_rfl

/-- The endpoint with zero copy probability has no finite odds. -/
theorem all_redraw_strict [Nonempty A] (N x : Nat) (G : Statistic) (R : A → Statistic)
    (hN : 0 < N) (hx : 0 < x)
    (h : ∀ a bs, bs.length = N → 0 < bs.count true → G bs < R a bs) :
    mixFlags 0 x N G < least (fun a => mixFlags 0 x N (R a)) := by
  let b := argmin (fun a => mixFlags 0 x N (R a))
  change mixFlags 0 x N G < mixFlags 0 x N (R b)
  rw [all_redraw, all_redraw]
  exact Nat.mul_lt_mul_of_pos_left (h b _ (List.length_replicate ..)
    (by simpa [List.count_replicate] using hN)) (Nat.pow_pos hx)

end Routing.Odds

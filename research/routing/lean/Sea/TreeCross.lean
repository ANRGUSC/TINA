import Std

/-!
Integer certificates for the seven-frame comparison.

The input is a list of Bernstein coefficients in increasing index order,
multiplied by a common positive denominator. The list and its scale come
from the exact enumeration. This file starts with those data.
The three lists represent Yt - Yq, Yt*Cq - Yq*Ct, and Yt*Lq - Yq*Lt,
where Y denotes deliveries, C attempts and L the sum of delivered delays.
The conversion from power coefficients and the real-root argument are
external to this integer proof.
-/

namespace Sea.TreeCross

def blend (M k a b : Int) : Int := (M - k) * a + k * b

/-- At depth n, the row is scaled by M^n. Only indices i with i+n < c.length
are used in the comparison. At the top, k/M represents persistence x = 1-r. -/
def casteljau (c : List Int) (M k : Int) : Nat → Nat → Int
  | 0, i => c.getD i 0
  | n+1, i => blend M k (casteljau c M k n i) (casteljau c M k n (i+1))

def value (c : List Int) (M k : Int) : Int :=
  casteljau c M k (c.length - 1) 0

abbrev Increasing (c : List Int) : Prop :=
  ∀ i : Fin (c.length - 1), c.getD i.val 0 < c.getD (i.val + 1) 0

theorem blend_strict {M k l a b : Int} (hk : k < l) (hab : a < b) :
    blend M k a b < blend M l a b := by
  have h := Int.mul_pos (Int.sub_pos_of_lt hk) (Int.sub_pos_of_lt hab)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h
  simp only [blend, Int.sub_mul]
  omega

theorem blend_rows {M k a b u v : Int} (hM : 0 < M) (hk : 0 ≤ k) (hkM : k ≤ M)
    (ha : a < u) (hb : b < v) : blend M k a b < blend M k u v := by
  by_cases h : k = 0
  · subst k
    simpa [blend] using Int.mul_lt_mul_of_pos_left ha hM
  · exact Int.add_lt_add_of_le_of_lt
      (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt ha) (by omega))
      (Int.mul_lt_mul_of_pos_left hb (by omega))

/-- Adjacent entries remain strictly ordered after each interpolation. -/
theorem adjacent {c : List Int} (hc : Increasing c) {M k : Int}
    (hM : 0 < M) (hk : 0 ≤ k) (hkM : k ≤ M) (n i : Nat) (hi : i + n + 1 < c.length) :
    casteljau c M k n i < casteljau c M k n (i+1) := by
  induction n generalizing i with
  | zero => exact hc ⟨i, by omega⟩
  | succ n ih =>
    rw [casteljau, casteljau.eq_2 c M k (i+1) n]
    exact blend_rows hM hk hkM (ih i (by omega)) (ih (i+1) (by omega))

theorem row_strict {c : List Int} (hc : Increasing c) {M k l : Int}
    (hk : 0 ≤ k) (hkl : k < l) (hl : l ≤ M) (n i : Nat) (hi : i+n+1 < c.length) :
    casteljau c M k (n+1) i < casteljau c M l (n+1) i := by
  induction n generalizing i with
  | zero =>
    simp only [casteljau]
    exact blend_strict hkl (hc ⟨i, by omega⟩)
  | succ n ih =>
    rw [casteljau, casteljau.eq_2 c M l]
    have hM : 0 < M := by omega
    exact Int.lt_trans
      (blend_strict hkl (adjacent hc hM hk (by omega) (n+1) i hi))
      (blend_rows hM (by omega) hl (ih i (by omega)) (ih (i+1) (by omega)))

/-- Strict increase in x = k/M on every fixed grid, including both endpoints. -/
theorem value_strict {c : List Int} (hc : Increasing c) (hn : 2 ≤ c.length)
    {M k l : Int} (hk : 0 ≤ k) (hkl : k < l) (hl : l ≤ M) :
    value c M k < value c M l := by
  unfold value
  rw [show c.length - 1 = c.length - 2 + 1 by omega]
  exact row_strict hc hk hkl hl _ _ (by omega)

/-- Homogeneity lets two rational inputs use one grid without changing signs. -/
theorem row_scale (c : List Int) (M k z : Int) (n i : Nat) :
    casteljau c (z*M) (z*k) n i = z^n * casteljau c M k n i := by
  induction n generalizing i with
  | zero => simp [casteljau]
  | succ n ih =>
    rw [casteljau, casteljau.eq_2 c M k, ih i, ih (i+1), Int.pow_succ]
    simp only [blend, ← Int.mul_sub, Int.mul_add]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem value_scale (c : List Int) (M k z : Int) :
    value c (z*M) (z*k) = z^(c.length-1) * value c M k :=
  row_scale c M k z _ _

/-- When p/M < q/N, the advantage at q/N is smaller. Both sides are
compared at the common denominator M*N. The endpoint bounds suffice. -/
theorem rational_strict {c : List Int} (hc : Increasing c) (hn : 2 ≤ c.length)
    {M N p q : Int} (hM : 0 < M) (hN : 0 < N) (hp : 0 ≤ p) (hq : q ≤ N)
    (h : N*p < M*q) :
    M^(c.length-1) * value c N (N-q) < N^(c.length-1) * value c M (M-p) := by
  rw [← value_scale, ← value_scale, Int.mul_comm N M]
  apply value_strict hc hn
  · exact Int.mul_nonneg (Int.le_of_lt hM) (Int.sub_nonneg_of_le hq)
  · rw [Int.mul_sub, Int.mul_sub, Int.mul_comm N M]
    omega
  · rw [Int.mul_comm M N]
    exact Int.mul_le_mul_of_nonneg_left (Int.sub_le_self M hp) (Int.le_of_lt hN)

theorem rational_le {c : List Int} (hc : Increasing c) (hn : 2 ≤ c.length)
    {M N p q : Int} (hM : 0 < M) (hN : 0 < N) (hp : 0 ≤ p) (hq : q ≤ N)
    (h : N*p ≤ M*q) :
    M^(c.length-1) * value c N (N-q) ≤ N^(c.length-1) * value c M (M-p) := by
  by_cases he : N*p = M*q
  · rw [← value_scale, ← value_scale, Int.mul_comm N M,
        Int.mul_sub, Int.mul_sub, Int.mul_comm N M, he]
    exact Int.le_refl _
  · exact Int.le_of_lt (rational_strict hc hn hM hN hp hq (by omega))

/-- Any two rational ties must coincide. No existence claim is needed. -/
theorem rational_tie_unique {c : List Int} (hc : Increasing c) (hn : 2 ≤ c.length)
    {M N p q : Int} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 ≤ p) (hpM : p ≤ M) (hq : 0 ≤ q) (hqN : q ≤ N)
    (a : value c M (M-p) = 0) (b : value c N (N-q) = 0) :
    N*p = M*q := by
  have u := rational_strict hc hn hM hN hp hqN
  have v := rational_strict hc hn hN hM hq hpM
  rw [a, b, Int.mul_zero, Int.mul_zero] at u v
  exact Int.le_antisymm
    (Int.le_of_not_gt (fun h => Int.lt_irrefl 0 (v h)))
    (Int.le_of_not_gt (fun h => Int.lt_irrefl 0 (u h)))

theorem positive_below {c : List Int} (hc : Increasing c) (hn : 2 ≤ c.length)
    {M N p q : Int} (hM : 0 < M) (hN : 0 < N) (hp : 0 ≤ p) (hq : q ≤ N)
    (h : N*p ≤ M*q) (a : 0 < value c N (N-q)) :
    0 < value c M (M-p) := by
  have ht := Int.lt_of_lt_of_le (Int.mul_pos (Int.pow_pos hM) a)
    (rational_le hc hn hM hN hp hq h)
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (Int.pow_pos (m := c.length-1) hN))
  rwa [Int.mul_zero]

theorem negative_above {c : List Int} (hc : Increasing c) (hn : 2 ≤ c.length)
    {M N p q : Int} (hM : 0 < M) (hN : 0 < N) (hp : 0 ≤ p) (hq : q ≤ N)
    (h : N*p ≤ M*q) (a : value c M (M-p) < 0) :
    value c N (N-q) < 0 := by
  have ht := Int.lt_of_le_of_lt (rational_le hc hn hM hN hp hq h)
    (Int.mul_neg_of_pos_of_neg (Int.pow_pos hN) a)
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (Int.pow_pos (m := c.length-1) hM))
  rwa [Int.mul_zero]

def deliveryScale : Int := 6250000000000000000000
def delivery : List Int :=
  [-2285146408153431900000,
   -1519986926894705724000,
   -610631550423668856432,
   476003984648113173084,
   1747841582535950925681,
   3213491866797570232245,
   4912649063077447022415]

theorem delivery_increasing : Increasing delivery := by decide +kernel

theorem delivery_bracket :
    0 < value delivery 100000000 (100000000 - 58962115) ∧
    value delivery 100000000 (100000000 - 58962116) < 0 := by decide +kernel

def priceScale : Int := 195312500000000000000000000000000000000000
def price : List Int :=
  [-1380766899487099570647567563800496250000000,
   -1222026682275505964723112178101398261250000,
   -1048970282284662375402236336669565601050000,
   -860522365197726925186597493583553151535750,
   -656443162305122016068314438191183202626000,
   -437076258546608896880736104355386292201750,
   -203081682407395201410024395051309167727097,
   44853658800635590471195324292867009765031,
   306332757852924691414682225942133137704884,
   581592044601953088611229862718376260436192,
   871876968512990084885024318195804939215230]

theorem price_increasing : Increasing price := by decide +kernel

theorem price_bracket :
    0 < value price 100000000 (100000000 - 32370065) ∧
    value price 100000000 (100000000 - 32370066) < 0 := by decide +kernel

def delayScale : Int := 5371093750000000000000000000000000000000000
def delay : List Int :=
  [19368969740042967439296835320712640820312500,
   20704026210529751086569357880452095445312500,
   22192629957467741891899291434718732441531250,
   23809742046768465389286757381384530939548750,
   25549036959050972203297756531723984222401200,
   27429859004607711887994349365312451045572125,
   29509833476605839443125535548691765306060405,
   31900882761528155844689950951804121925670424,
   34785236712026373104671794452219565048985436,
   38426249035873377846216374595853108452981530,
   43168385079764160945852932812455794737116260,
   49402932262489331494030601335542677024183090]

theorem delay_increasing : Increasing delay := by decide +kernel

theorem delay_start : 0 < value delay 1 0 := by decide +kernel

theorem scales_positive : 0 < deliveryScale ∧ 0 < priceScale ∧ 0 < delayScale := by
  decide +kernel

/-- Exact signs for redraw rate r = p/M outside the two open brackets.
The two price and two delivery implications include their respective
endpoints. A positive cross product means an advantage for the tree. -/
theorem rational_signs {M p : Int} (hM : 0 < M) (hp : 0 ≤ p) (hpM : p ≤ M) :
    (100000000*p ≤ M*32370065 → 0 < value price M (M-p)) ∧
    (M*32370066 ≤ 100000000*p → value price M (M-p) < 0) ∧
    (100000000*p ≤ M*58962115 → 0 < value delivery M (M-p)) ∧
    (M*58962116 ≤ 100000000*p → value delivery M (M-p) < 0) ∧
    0 < value delay M (M-p) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · exact positive_below price_increasing (by decide) hM (by decide) hp
      (by decide) h price_bracket.1
  · exact negative_above price_increasing (by decide) (by decide) hM
      (by decide) hpM h price_bracket.2
  · exact positive_below delivery_increasing (by decide) hM (by decide) hp
      (by decide) h delivery_bracket.1
  · exact negative_above delivery_increasing (by decide) (by decide) hM
      (by decide) hpM h delivery_bracket.2
  · exact positive_below delay_increasing (by decide) (N := 1) (q := 1)
      hM (by decide) hp (by decide) (by omega) delay_start

end Sea.TreeCross

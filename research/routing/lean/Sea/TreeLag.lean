import Std

/-!
# One selected ACK with two-frame-old reports

Write the contrast and persistence as d/n and z/n. The old reports give
prior means x/n and u/n on the probed and unprobed links, with x,u = ±z.
All arithmetic is exact over the integers. The conditioning on histories
and the translation to long-run rates are in the accompanying proof.
-/
namespace Routing.TreeLag

/-- The two ACK probabilities have numerators n² ± dx over 2n².
Multiplying each posterior mean by its probability clears its denominator.
Thus this sum is 2n³ times the conditional expected best sign before the
last forecast step. -/
def conditional (n d x u : Int) : Int :=
  max ((x+d)*(n*n)) (u*(n*n+d*x)) + max ((x-d)*(n*n)) (u*(n*n-d*x))

theorem equal_signs (n d x : Int) (h : 0 ≤ d*(n*n-x*x)) :
    conditional n d x x = 2*(x*(n*n)) + d*(n*n-x*x) := by
  simp only [conditional, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub,
    Int.mul_left_comm x d] at *
  omega

theorem opposite_signs (n d z : Int) (hz : 0 ≤ z*(n*n)) (hd : 0 ≤ d*(n*n+z*z)) :
    conditional n d z (-z) = max (2*(z*(n*n))) (d*(n*n+z*z)) ∧
    conditional n d (-z) z = max (2*(z*(n*n))) (d*(n*n+z*z)) := by
  simp only [conditional, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub,
    Int.neg_mul, Int.mul_neg, Int.mul_left_comm z d] at *
  omega

/-- Sum over the four old sign pairs. The two mixed pairs allow independent
probe choices. In each equal pair the labels make no difference. -/
def table (n d z : Int) (probe₁ probe₂ : Bool) : Int :=
  conditional n d z z + conditional n d (-z) (-z) +
    (if probe₁ then conditional n d z (-z) else conditional n d (-z) z) +
    (if probe₂ then conditional n d (-z) z else conditional n d z (-z))

/-- Numerator of q = max{d/n, z/n + (d/n)(1-(z/n)²)/2} over 2n³. -/
def qNum (n d z : Int) : Int :=
  max (2*(d*(n*n))) (2*(z*(n*n)) + d*(n*n-z*z))

/-- The four-state sum divided by 8n³ is exactly q/2 for either probe. -/
theorem table_exact {n d z : Int} (hd : 0 ≤ d) (hz : 0 ≤ z) (hn : z ≤ n)
    (probe₁ probe₂ : Bool) : table n d z probe₁ probe₂ = 2 * qNum n d z := by
  have hn' := Int.le_trans hz hn
  have hnn := Int.mul_nonneg hn' hn'
  have hzz := Int.mul_nonneg hz hz
  have le := Int.mul_le_mul hn hn hz hn'
  have h := Int.mul_nonneg hd (show 0 ≤ n*n-z*z by omega)
  have hm : 0 ≤ d*(n*n-(-z)*(-z)) := by simpa only [Int.neg_mul_neg] using h
  obtain ⟨left, right⟩ := opposite_signs n d z (Int.mul_nonneg hz hnn)
    (Int.mul_nonneg hd (by omega))
  simp only [table, equal_signs n d z h, equal_signs n d (-z) hm, left, right,
    ite_self, qNum, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_add, Int.mul_sub]
  omega

/-- The threshold includes the tie. -/
theorem high_contrast_iff (n d z : Int) :
    qNum n d z = 2*(d*(n*n)) ↔ 2*(z*(n*n)) ≤ d*(n*n+z*z) := by
  simp only [qNum, Int.mul_sub, Int.mul_add]
  omega

theorem strict_q {n d z : Int} (hd : 0 < d) (hdn : d < n)
    (hz : 0 < z) (hzn : z < n) :
    2*(z*(n*n)) < qNum n d z ∧ qNum n d z < 2*(n*(n*n)) := by
  have hn := Int.lt_trans hz hzn
  have hnn := Int.mul_pos hn hn
  have sq := Int.mul_lt_mul hzn (Int.le_of_lt hzn) hz (Int.le_of_lt hn)
  have lower := Int.mul_pos hd (Int.sub_pos_of_lt sq)
  have first := Int.mul_lt_mul_of_pos_right hdn hnn
  have second := Int.mul_lt_mul_of_pos_right hdn (Int.sub_pos_of_lt sq)
  have slack := Int.mul_pos hn (Int.mul_pos (Int.sub_pos_of_lt hzn) (Int.sub_pos_of_lt hzn))
  have upper : z*(n*n) + z*(n*n) + n*(n*n-z*z) < n*(n*n) + n*(n*n) := by
    rw [Int.mul_left_comm z n n, Int.mul_comm z n]
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm z n, Int.mul_left_comm n z,
      ← Int.mul_assoc] at slack ⊢
    omega
  unfold qNum
  omega

/-- Delivery score over 8n⁵. Insert 2zn² for reports of age two,
qNum for age two plus the selected ACK, and 2n³ for age one. -/
def delivery (n d z q : Int) : Int := 4*n^5 + d*z*q

/-- Applying the forecast and the success law to the unaveraged table.
Both sides are in units of 1/(16n⁵). -/
theorem table_delivery {n d z : Int} (hd : 0 ≤ d) (hz : 0 ≤ z) (hn : z ≤ n)
    (probe₁ probe₂ : Bool) :
    8*n^5 + d*z*table n d z probe₁ probe₂ = 2 * delivery n d z (qNum n d z) := by
  rw [table_exact hd hz hn, delivery, Int.mul_left_comm (d*z) 2]
  omega

theorem strict_delivery {n d z : Int} (hd : 0 < d) (hdn : d < n)
    (hz : 0 < z) (hzn : z < n) :
    delivery n d z (2*(z*(n*n))) < delivery n d z (qNum n d z) ∧
    delivery n d z (qNum n d z) < delivery n d z (2*(n*(n*n))) := by
  obtain ⟨lo, hi⟩ := strict_q hd hdn hz hzn
  have h := Int.mul_pos hd hz
  exact ⟨Int.add_lt_add_left (Int.mul_lt_mul_of_pos_left lo h) _,
    Int.add_lt_add_left (Int.mul_lt_mul_of_pos_left hi h) _⟩

/-! ## Conditional loss on disagreement

Orient both priors by the received bit, so x and u here stand for yx
and yu. A failure exchanges the roles of staying and switching.
-/
def mass (n d x : Int) : Int := n*n + d*x

/-- Dividing by n times mass gives the signed posterior advantage
of staying on success or switching on failure. -/
def gap (n d x u : Int) : Int := (x+d)*(n*n) - u * mass n d x

theorem reversal_margin (n d z : Int) :
    gap n d (-z) z = d*(n*n+z*z) - 2*(z*(n*n)) := by
  simp only [gap, mass, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
    Int.mul_left_comm z d]
  omega

theorem gap_mono {n d a b u v : Int} (hd : 0 ≤ d) (hdn : d ≤ n)
    (ha : 0 ≤ mass n d a) (hb : 0 ≤ mass n d b) (hab : a ≤ b) (hvu : v ≤ u) :
    gap n d a u * mass n d b ≤ gap n d b v * mass n d a := by
  have hn := Int.le_trans hd hdn
  have le := Int.mul_le_mul hdn hdn hd hn
  have prior : (a+d)*mass n d b ≤ (b+d)*mass n d a := by
    have h := Int.mul_le_mul_of_nonneg_right hab (show 0 ≤ n*n-d*d by omega)
    simp only [mass, Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_comm,
      Int.mul_assoc, Int.mul_left_comm] at h ⊢
    omega
  unfold gap
  rw [Int.sub_mul, Int.sub_mul, Int.mul_right_comm _ (n*n),
    Int.mul_right_comm (b+d) (n*n), Int.mul_right_comm v]
  exact Int.sub_le_sub (Int.mul_le_mul_of_nonneg_right prior (Int.mul_nonneg hn hn))
    (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hvu ha) hb)

/-- The two endpoint ratios are L and M. Every disagreement costs between
these endpoints in posterior sign, including zero cost at the phase tie. -/
theorem mismatch_bounds {n d z x u : Int} (hd : 0 ≤ d) (hdn : d ≤ n)
    (hz : 0 ≤ z) (hzn : z < n) (high : 2*(z*(n*n)) ≤ d*(n*n+z*z))
    (hx : -z ≤ x ∧ x ≤ z) (hu : -z ≤ u ∧ u ≤ z) :
    0 < mass n d x ∧ 0 ≤ gap n d x u ∧
    gap n d (-z) z * mass n d x ≤ gap n d x u * mass n d (-z) ∧
    gap n d x u * mass n d z ≤ gap n d z (-z) * mass n d x := by
  have hn := Int.lt_of_le_of_lt hz hzn
  have base : 0 < mass n d (-z) := by
    have h₁ := Int.mul_le_mul_of_nonneg_right hdn hz
    have h₂ := Int.mul_lt_mul_of_pos_left hzn hn
    rw [mass, Int.mul_neg]
    omega
  have pos (a : Int) (h : -z ≤ a) : 0 < mass n d a :=
    Int.lt_of_lt_of_le base (Int.add_le_add_left (Int.mul_le_mul_of_nonneg_left h hd) _)
  have left := Int.le_of_lt base
  have mid := Int.le_of_lt (pos x hx.1)
  have right := Int.le_of_lt (pos z (by omega))
  have lo := gap_mono hd hdn left mid hx.1 hu.2
  have hi := gap_mono hd hdn mid right hx.2 hu.1
  have h : 0 ≤ gap n d (-z) z := by rw [reversal_margin]; omega
  exact ⟨pos x hx.1, Int.nonneg_of_mul_nonneg_left
    (Int.le_trans (Int.mul_nonneg h mid) lo) base, lo, hi⟩

/-- Above or at the threshold, the maxima are attained by staying
on success and switching on failure, for every pair of admissible priors. -/
theorem feedback_optimal {n d z x u : Int} (hd : 0 ≤ d) (hdn : d ≤ n)
    (hz : 0 ≤ z) (hzn : z < n) (high : 2*(z*(n*n)) ≤ d*(n*n+z*z))
    (hx : -z ≤ x ∧ x ≤ z) (hu : -z ≤ u ∧ u ≤ z) :
    conditional n d x u = (x+d)*(n*n) + u*(n*n-d*x) := by
  have ack := (mismatch_bounds hd hdn hz hzn high hx hu).2.1
  have miss := (mismatch_bounds (x := -x) (u := -u) hd hdn hz hzn high
    (by omega) (by omega)).2.1
  simp only [gap, mass, conditional, Int.mul_neg, Int.add_mul, Int.neg_mul,
    Int.mul_add, Int.sub_mul, Int.mul_sub] at ack miss ⊢
  omega

end Routing.TreeLag

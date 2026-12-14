import Sea.BellmanDrift

/-!
# Local Bellman errors at a rare redraw scale

Every state has a nonempty finite menu. Rows have common mass W.
A payment at depth j has numerator on the grid scale * W^j.
Actions minimizing the exact and approximate backups may differ.
-/

namespace Routing.RareResidual

open BellmanDrift

variable {S : Type}

/-- Pointwise two-sided error in the current numerator units. -/
def Within (e : Int) (u v : S → Int) : Prop :=
  ∀ s, u s ≤ v s + e ∧ v s ≤ u s + e

theorem Within.add {u v w : S → Int} {e f : Int}
    (h : Within e u v) (g : Within f v w) : Within (e + f) u w := by
  intro s
  have := h s
  have := g s
  omega

theorem Within.mono {u v : S → Int} {e f : Int}
    (h : Within e u v) (le : e ≤ f) : Within f u v := by
  intro s
  have := h s
  omega

/-- A single signed row preserves an upper comparison up to its total mass. -/
theorem row_upper {u v : S → Int} {e : Int} (h : ∀ s, u s ≤ v s + e)
    (scale : Int) (r : Row S) : score scale u r ≤ score scale v r + mass r * e := by
  have hs := score_bound scale 1 (-e) u v (by
    intro s
    have := h s
    omega) r
  rw [Int.one_mul, Int.one_mul, Int.mul_neg] at hs
  omega

/-- An arbitrary nonnegative initial law can have a different mass. -/
theorem initial {u v : S → Int} {e : Int} (h : Within e u v) (μ : Row S) :
    score 0 u μ ≤ score 0 v μ + mass μ * e ∧ score 0 v μ ≤ score 0 u μ + mass μ * e :=
  ⟨row_upper (fun s => (h s).1) 0 μ, row_upper (fun s => (h s).2) 0 μ⟩

theorem lower_minimum (f : Row S → Int) (a : Row S) (bs : List (Row S)) (x : Int)
    (h : ∀ r, r ∈ a :: bs → x ≤ f r) : x ≤ minimum f a bs := by
  induction bs with
  | nil => exact h a (List.mem_cons_self ..)
  | cons b bs ih =>
    rw [minimum, Int.le_min]
    exact ⟨h b (by simp), ih (fun r hr => h r (by
      simp only [List.mem_cons] at hr ⊢
      exact hr.imp_right Or.inr))⟩

theorem minimum_le_row (f : Row S → Int) (a : Row S) (bs : List (Row S))
    (r : Row S) (hr : r ∈ a :: bs) : minimum f a bs ≤ f r := by
  induction bs with
  | nil =>
    simp only [List.mem_singleton] at hr
    subst r
    exact Int.le_refl _
  | cons b bs ih =>
    rw [minimum]
    by_cases h : r = b
    · subst r
      exact Int.min_le_left ..
    · apply Int.le_trans (Int.min_le_right ..)
      apply ih
      simp only [List.mem_cons] at hr ⊢
      exact hr.imp_right (fun h' => h'.resolve_left h)

/-- Unnormalized backup at the current cost scale. -/
def backup (K : Kernel S) (scale : Int) (v : S → Int) (s : S) : Int :=
  minimum (score scale v) (K.first s) (K.rest s)

/-- A lower bound on all controls and one upper witness per state suffice. -/
theorem certify (K : Kernel S) (scale e : Int) (u target : S → Int)
    (lo : ∀ s r, r ∈ K.first s :: K.rest s → target s ≤ score scale u r + e)
    (hi : ∀ s, ∃ r ∈ K.first s :: K.rest s, score scale u r ≤ target s + e) :
    Within e (backup K scale u) target := by
  intro s
  obtain ⟨r, hr, upper⟩ := hi s
  refine ⟨Int.le_trans (minimum_le_row _ _ _ _ hr) upper, ?_⟩
  have lower : target s - e ≤ backup K scale u s := by
    apply lower_minimum
    intro b hb
    have := lo s b hb
    omega
  omega

theorem backup_upper (K : Kernel S) (scale : Int) {u v : S → Int} {e : Int}
    (h : ∀ s, u s ≤ v s + e) (s : S) :
    backup K scale u s ≤ backup K scale v s + K.W * e := by
  have lower : backup K scale u s - K.W * e ≤ backup K scale v s := by
    apply lower_minimum
    intro r hr
    have hs := row_upper h scale r
    rw [K.uniform s r hr] at hs
    have hm : backup K scale u s ≤ score scale u r := minimum_le_row _ _ _ _ hr
    omega
  omega

/-- Dividing the output by W cancels the multiplier on the error. -/
theorem nonexpansive (K : Kernel S) (scale : Int) {u v : S → Int} {e : Int}
    (h : Within e u v) : Within (K.W * e) (backup K scale u) (backup K scale v) :=
  fun s => ⟨backup_upper K scale (fun t => (h t).1) s,
            backup_upper K scale (fun t => (h t).2) s⟩

/-- Terminal values may include the exact solution of a short final block. -/
def exactValue (K : Kernel S) (scale : Int) (terminal : S → Int) : Nat → S → Int
  | 0 => terminal
  | j+1 => backup K (scale * (K.W : Int)^j) (exactValue K scale terminal j)

def total (eps : Nat → Int) : Nat → Int
  | 0 => 0
  | j+1 => total eps j + eps j

/-- Each residual has the denominator of the next value vector. The bound
is valid for the requested finite prefix of checks alone. -/
theorem telescope (K : Kernel S) (scale : Int) (terminal : S → Int)
    (A : Nat → S → Int) (burn : Int) (eps : Nat → Int) (n : Nat)
    (start : Within burn terminal (A 0))
    (step : ∀ j, j < n → Within ((K.W : Int)^(j+1) * eps j)
      (backup K (scale * (K.W : Int)^j) (A j)) (A (j+1))) :
    Within ((K.W : Int)^n * (burn + total eps n)) (exactValue K scale terminal n) (A n) := by
  induction n with
  | zero => simpa [exactValue, total] using start
  | succ n ih =>
    have prev := ih (fun j hj => step j (by omega))
    have next := (nonexpansive K (scale * (K.W : Int)^n) prev).add (step n (by omega))
    rw [exactValue, total, ← Int.add_assoc, Int.mul_add _ (burn + total eps n)]
    simpa only [Int.pow_succ, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using next

/-- End-to-end check from individual row inequalities. At each depth the
upper witness can change with the state, including on a tie. -/
theorem from_rows (K : Kernel S) (scale : Int) (terminal : S → Int)
    (A : Nat → S → Int) (burn : Int) (eps : Nat → Int) (n : Nat)
    (start : Within burn terminal (A 0))
    (lo : ∀ j, j < n → ∀ s r, r ∈ K.first s :: K.rest s →
      A (j+1) s ≤ score (scale * (K.W : Int)^j) (A j) r + (K.W : Int)^(j+1) * eps j)
    (hi : ∀ j, j < n → ∀ s, ∃ r ∈ K.first s :: K.rest s,
      score (scale * (K.W : Int)^j) (A j) r ≤ A (j+1) s + (K.W : Int)^(j+1) * eps j) :
    Within ((K.W : Int)^n * (burn + total eps n)) (exactValue K scale terminal n) (A n) :=
  telescope K scale terminal A burn eps n start
    (fun j hj => certify K _ _ _ _ (lo j hj) (hi j hj))

theorem total_constant (e : Int) (n : Nat) :
    total (fun _ => e) n = (n : Int) * e := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem uniform (K : Kernel S) (scale : Int) (terminal : S → Int)
    (A : Nat → S → Int) (burn e : Int) (n : Nat)
    (start : Within burn terminal (A 0))
    (step : ∀ j, j < n → Within ((K.W : Int)^(j+1) * e)
      (backup K (scale * (K.W : Int)^j) (A j)) (A (j+1))) :
    Within ((K.W : Int)^n * (burn + n * e)) (exactValue K scale terminal n) (A n) := by
  have bound := telescope K scale terminal A burn (fun _ => e) n start step
  rwa [total_constant] at bound

/-- Clear denominators for r = a / (d*N). On scale L*(d*N)^2, a burn
error B*r and at most N errors C*r^2 give (B*a*d + C*a^2) / (d^2*N). -/
theorem rare (K : Kernel S) (terminal : S → Int) (A : Nat → S → Int)
    (L a d B C : Int) (N n : Nat) (hn : n ≤ N)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (start : Within (L * (B * a * (d * N))) terminal (A 0))
    (step : ∀ j, j < n → Within ((K.W : Int)^(j+1) * (L * (C * a * a)))
      (backup K (L * (d * N)^2 * (K.W : Int)^j) (A j)) (A (j+1))) :
    Within ((K.W : Int)^n * (L * N * (B * a * d + C * a * a)))
      (exactValue K (L * (d * N)^2) terminal n) (A n) := by
  have bound := uniform K (L * (d * N)^2) terminal A _ _ n start step
  have pos := Int.mul_nonneg hL (Int.mul_nonneg (Int.mul_nonneg hC ha) ha)
  have inc := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hn) pos
  have add := Int.add_le_add_left inc (L * (B * a * (d * N)))
  have lift := bound.mono (Int.mul_le_mul_of_nonneg_left add (Int.pow_nonneg (Int.ofNat_nonneg K.W)))
  simpa only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using lift

end Routing.RareResidual

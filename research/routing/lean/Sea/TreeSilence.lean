import Std

/- The failure-only part of the retained data estimator on an isolated exit.
   Time counts actual attempts. Inserting idle or control turns is harmless
   only if they leave this state unchanged. -/
namespace Sea.TreeSilence

structure Counter where
  cost : Nat
  tried : Nat
  hits : Nat
deriving DecidableEq, Repr

def fresh : Counter := ⟨10, 0, 0⟩

def blend (g old sample : Nat) : Nat := ((10-g)*old+g*sample)/10

def fail (w g : Nat) (c : Counter) : Counter :=
  if c.tried + 1 < w then ⟨c.cost, c.tried+1, c.hits⟩
  else if c.hits = 0 then ⟨blend g c.cost (10*(c.tried+1)), c.tried+1, 0⟩
  else ⟨blend g c.cost (10*(c.tried+1)/c.hits), 0, 0⟩

def run (w g : Nat) : Nat → Counter → Counter
  | 0, c => c
  | n+1, c => run w g n (fail w g c)

theorem blend_mono (g a b u v : Nat) (h : a ≤ b) (j : u ≤ v) :
    blend g a u ≤ blend g b v :=
  by
    have := Nat.add_le_add (Nat.mul_le_mul_left (10-g) h) (Nat.mul_le_mul_left g j)
    unfold blend
    omega

theorem floor_cost (g a u : Nat) (hg : g ≤ 10) (ha : 10 ≤ a) (hu : 10 ≤ u) :
    10 ≤ blend g a u := by
  apply Nat.le_trans _ (blend_mono g 10 a 10 u ha hu)
  unfold blend
  omega

theorem fail_valid (w g : Nat) (c : Counter) (hg : g ≤ 10)
    (hc : 10 ≤ c.cost) (hs : c.hits ≤ c.tried) :
    10 ≤ (fail w g c).cost ∧ (fail w g c).hits ≤ (fail w g c).tried := by
  unfold fail
  split
  · exact ⟨hc, Nat.le.step hs⟩
  split
  · exact ⟨floor_cost _ _ _ hg hc (by omega), Nat.zero_le _⟩
  · refine ⟨floor_cost _ _ _ hg hc ?_, Nat.zero_le _⟩
    exact (Nat.le_div_iff_mul_le (by omega : 0 < c.hits)).2 (by omega)

/-- A partially successful window clears within its remaining length. -/
theorem clear (w g m : Nat) (c : Counter) (hg : g ≤ 10)
    (hc : 10 ≤ c.cost) (hs : c.hits ≤ c.tried)
    (ht : c.hits = 0 ∨ (c.tried < w ∧ w ≤ c.tried + m)) :
    (run w g m c).hits = 0 ∧ 10 ≤ (run w g m c).cost := by
  induction m generalizing c with
  | zero =>
    simp only [run]
    exact ⟨by omega, hc⟩
  | succ m ih =>
    rw [run]
    have h := fail_valid w g c hg hc hs
    apply ih _ h.1 h.2
    unfold fail
    split
    · simp only
      omega
    · split <;> exact Or.inl rfl

theorem empty_run (w g m : Nat) (c : Counter) (h : c.hits = 0) :
    (run w g m c).hits = 0 ∧ (run w g m c).tried = c.tried + m := by
  induction m generalizing c with
  | zero => exact ⟨h,rfl⟩
  | succ m ih =>
    have j : (fail w g c).hits = 0 ∧ (fail w g c).tried = c.tried+1 := by
      simp only [fail,h,if_true]
      split <;> simp
    rw [run]
    refine ⟨(ih _ j.1).1, ?_⟩
    rw [(ih _ j.1).2, j.2]
    omega

theorem run_succ (w g m : Nat) (c : Counter) :
    run w g (m+1) c = fail w g (run w g m c) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih => exact ih (fail w g c)

theorem initial_cost (w g m : Nat) (h : m < w) :
    (run w g m fresh).cost = 10 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have u := empty_run w g m fresh rfl
    have j : (run w g m fresh).tried + 1 < w := by
      rw [u.2]
      simpa only [fresh,Nat.zero_add] using h
    rw [run_succ,fail,if_pos j]
    exact ih (by omega)

theorem clean_lower (w g m : Nat) (c : Counter) (hg : g ≤ 10)
    (hc : 10 ≤ c.cost) (hs : c.hits = 0) :
    10 ≤ (run w g m fresh).cost ∧
    (run w g m fresh).cost ≤ (run w g m c).cost := by
  induction m with
  | zero => exact ⟨Nat.le_refl _,hc⟩
  | succ m ih =>
    have u := empty_run w g m fresh rfl
    have v := empty_run w g m c hs
    have h := fail_valid w g (run w g m fresh) hg ih.1 (by rw [u.1]; omega)
    rw [run_succ,run_succ]
    refine ⟨h.1, ?_⟩
    have htr : (run w g m fresh).tried ≤ (run w g m c).tried := by
      rw [u.2,v.2]
      simp [fresh]
    unfold fail
    simp only [u.1, v.1, if_true]
    split
    · split
      · exact ih.2
      · have hj : (run w g m fresh).cost = 10 := by
          apply initial_cost
          omega
        rw [hj]
        exact floor_cost _ _ _ hg (Nat.le_trans ih.1 ih.2) (by omega)
    · split
      · omega
      · exact blend_mono _ _ _ _ _ ih.2 (by omega)

theorem run_add (w g i j : Nat) (c : Counter) :
    run w g (i+j) c = run w g j (run w g i c) := by
  induction i generalizing c with
  | zero => simp [run]
  | succ i ih =>
    rw [Nat.succ_add,run,run]
    apply ih

theorem bound (w g m : Nat) (hw : w ≤ m+1) :
    g*(m+1) ≤ (run w g (m+1) fresh).cost := by
  have u := empty_run w g m fresh rfl
  have j : (run w g m fresh).tried = m := by simpa [fresh] using u.2
  rw [run_succ,fail,if_neg (by omega),if_pos u.1]
  simp only [blend, j]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).2
  rw [Nat.mul_assoc, Nat.mul_comm (m+1) 10]
  exact Nat.le_add_left _ _

/-- A sufficient run from any partial window. No packet identity assumption. -/
theorem shutdown (w g k v b : Nat) (c : Counter) (hg : g ≤ 10)
    (hc : 10 ≤ c.cost) (hs : c.hits ≤ c.tried)
    (hv : c.hits = 0 ∨ c.tried < w)
    (hb : 10*k ≤ v*(run w g b fresh).cost) (q : Nat) (hq : q ≤ k) :
    10*q ≤ v*(run w g (w-1+b) c).cost := by
  rw [run_add]
  have hx := clear w g (w-1) c hg hc hs (by omega)
  have hy := clean_lower w g b _ hg hx.2 hx.1
  exact Nat.le_trans (Nat.mul_le_mul_left 10 hq) (Nat.le_trans hb (Nat.mul_le_mul_left v hy.2))

def opportunities (v : Nat) (step : Counter → Bool → Counter) :
    Counter → List (Nat × Bool) → Nat
  | _, [] => 0
  | c, (q,x)::xs => if v*c.cost < 10*q then 1 + opportunities v step (step c x) xs
                    else opportunities v step c xs

theorem no_more (k v : Nat) (step : Counter → Bool → Counter) (c : Counter)
    (h : 10*k ≤ v*c.cost) (turns : List (Nat × Bool))
    (hk : ∀ t ∈ turns, t.1 ≤ k) : opportunities v step c turns = 0 := by
  induction turns with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨q,x⟩ := t
    have hq : q ≤ k := hk (q,x) (by simp)
    rw [opportunities, if_neg (by omega)]
    exact ih (fun t ht => hk t (by simp [ht]))

end Sea.TreeSilence

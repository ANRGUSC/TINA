import Std

/-!
# Prediction from a delayed history

The state is the identity of the one working link. Each edge of the
history tree either preserves it (weight s) or flips it (weight f).
The subtree rooted at *every* history has these weights. This is the
independence assumption on future innovations. All masses below are
integers. For probabilities divide by the total mass, assuming s + f > 0.

The tree is independent of the controller. A controller can use any
information constant over completions of an exposed prefix. Its output
is the physical link used on this opportunity, with none for no use.
-/
namespace Forecast

/-- Truth at the present instant, then all earlier truths newest first. -/
structure History where
  now : Bool
  older : List Bool
  deriving DecidableEq, Repr

def step (h : History) (flip : Bool) : History :=
  ⟨if flip then !h.now else h.now, h.now :: h.older⟩

/-- Stop at the oldest available history if asked to rewind beyond it.
The horizon results restrict every lookup to the generated time span. -/
def prev (h : History) : History :=
  match h.older with
  | [] => h
  | b :: bs => ⟨b, bs⟩

def rewind : Nat → History → History
  | 0, h => h
  | d+1, h => rewind d (prev h)

def hold : Nat → History → History
  | 0, h => h
  | d+1, h => step (hold d h) false

theorem rewind_step (d : Nat) (h : History) (b : Bool) :
    rewind (d+1) (step h b) = rewind d h := rfl

theorem rewind_hold (d : Nat) (h : History) : rewind d (hold d h) = h := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

theorem rewind_add (m n : Nat) (h : History) :
    rewind (m+n) h = rewind n (rewind m h) := by
  induction m generalizing h with
  | zero => simp only [Nat.zero_add, rewind]
  | succ m ih => rw [Nat.succ_add, rewind, rewind, ih]

/-- Sum a terminal statistic over all weighted continuations of h. -/
def tree (s f : Nat) : Nat → History → (History → Nat) → Nat
  | 0, h, g => g h
  | n+1, h, g => s * tree s f n (step h false) g + f * tree s f n (step h true) g

theorem tree_const (s f n : Nat) (h : History) (c : Nat) :
    tree s f n h (fun _ => c) = (s+f)^n * c := by
  induction n generalizing h with
  | zero => simp [tree]
  | succ n ih =>
    rw [tree, ih, ih, ← Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm (s+f), ← Nat.pow_succ]

theorem tree_mass (s f n : Nat) (h : History) :
    tree s f n h (fun _ => 1) = (s+f)^n := by rw [tree_const, Nat.mul_one]

theorem tree_add (s f n : Nat) (h : History) (g j : History → Nat) :
    tree s f n h (fun k => g k + j k) = tree s f n h g + tree s f n h j := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [tree, ih, Nat.mul_add]; omega

theorem tree_scale (s f n : Nat) (h : History) (c : Nat) (g : History → Nat) :
    tree s f n h (fun k => c * g k) = c * tree s f n h g := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [tree, ih, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]

theorem tree_mono (s f n : Nat) (h : History) (g j : History → Nat)
    (hle : ∀ k, g k ≤ j k) : tree s f n h g ≤ tree s f n h j := by
  induction n generalizing h with
  | zero => exact hle h
  | succ n ih =>
    rw [tree, tree]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (Nat.mul_le_mul_left _ (ih _))

/-- Only extensions of h appear at depth n, so the statistic need
agree with its replacement only there. -/
theorem tree_congr (s f n : Nat) (h : History) (g j : History → Nat)
    (he : ∀ k, rewind n k = h → g k = j k) :
    tree s f n h g = tree s f n h j := by
  induction n generalizing h with
  | zero => exact he h rfl
  | succ n ih =>
    have child (b : Bool) : tree s f n (step h b) g = tree s f n (step h b) j := by
      apply ih
      intro k hk
      apply he
      rw [rewind_add, hk]
      rfl
    rw [tree, tree, child, child]

theorem tree_split (s f m n : Nat) (h : History) (g : History → Nat) :
    tree s f (m+n) h g = tree s f m h (fun k => tree s f n k g) := by
  induction m generalizing h with
  | zero => rw [Nat.zero_add, tree]
  | succ m ih => rw [Nat.succ_add, tree, tree, ih, ih]

theorem tree_rewind (s f n : Nat) (h : History) (g : History → Nat) :
    tree s f n h (fun k => g (rewind n k)) = (s+f)^n * g h := by
  rw [tree_congr s f n h _ (fun _ => g h) (fun k hk => congrArg g hk), tree_const]

theorem tree_omit (s f m n : Nat) (h : History) (g : History → Nat) :
    tree s f (m+n) h (fun k => g (rewind n k)) = (s+f)^n * tree s f m h g := by
  rw [tree_split]
  simp only [tree_rewind, tree_scale]

/-- A wasted opportunity includes idling or using the unavailable link. -/
def miss (a : Option Bool) (b : Bool) : Nat := if a = some b then 0 else 1

/-- An odd number of flips changes the link. The first entry counts
odd parity and the second counts even parity, including the empty path. -/
def parity (s f : Nat) : Nat → Nat × Nat
  | 0 => (0, 1)
  | d+1 =>
    let q := parity s f d
    (s * q.1 + f * q.2, s * q.2 + f * q.1)

def wrong (s f d : Nat) : Nat := (parity s f d).1
def right (s f d : Nat) : Nat := (parity s f d).2

theorem wrong_succ (s f d : Nat) :
    wrong s f (d+1) = s * wrong s f d + f * right s f d := rfl

theorem right_succ (s f d : Nat) :
    right s f (d+1) = s * right s f d + f * wrong s f d := rfl

/-- Derive both prediction losses on the physical history tree, from
either initial identity and with no restriction on its past. -/
theorem binary_losses (s f d : Nat) (h : History) :
    tree s f d h (fun k => miss (some h.now) k.now) = wrong s f d ∧
    tree s f d h (fun k => miss (some (!h.now)) k.now) = right s f d := by
  induction d generalizing h with
  | zero => cases h with | mk b bs => cases b <;> constructor <;> rfl
  | succ d ih =>
    have stay := ih (step h false)
    have flip := ih (step h true)
    simp only [step, Bool.false_eq_true, ↓reduceIte, Bool.not_not] at stay flip
    rw [tree, tree, wrong_succ, right_succ]
    simp only [step, Bool.false_eq_true, ↓reduceIte, stay.1, stay.2, flip.1, flip.2, and_self]

theorem parity_total (s f d : Nat) : wrong s f d + right s f d = (s+f)^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [wrong_succ, right_succ, Nat.pow_succ, ← ih]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm]
    omega

theorem parity_gap (s f d : Nat) (hs : f ≤ s) :
    right s f d = wrong s f d + (s-f)^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [right_succ, wrong_succ, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_add]
    have e : (s-f)^d * (s-f+f) = (s-f)^d * s := by rw [Nat.sub_add_cancel hs]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm] at e ⊢
    omega

theorem wrong_formula (s f d : Nat) (hs : f ≤ s) :
    2 * wrong s f d + (s-f)^d = (s+f)^d := by
  rw [← parity_total, parity_gap s f d hs, Nat.two_mul, Nat.add_assoc]

theorem wrong_step (s f d : Nat) (hs : f ≤ s) :
    wrong s f (d+1) = (s+f) * wrong s f d + f * (s-f)^d := by
  rw [wrong_succ, parity_gap s f d hs, Nat.add_mul, Nat.mul_add, Nat.add_assoc]

/-- The price above the minimum on a fixed exposed prefix. Idling
forfeits every success. Using the opposite link forfeits the parity gap. -/
def excess (s f d : Nat) (a : Option Bool) (seen : Bool) : Nat :=
  match a with
  | none => right s f d
  | some b => if b = seen then 0 else (s-f)^d

theorem fixed_exact (s f d : Nat) (hs : f ≤ s) (h : History) (a : Option Bool) :
    tree s f d h (fun k => miss a k.now) = wrong s f d + excess s f d a h.now := by
  cases a with
  | none =>
    simp only [miss, reduceCtorEq, ↓reduceIte, tree_mass, excess, parity_total]
  | some b =>
    by_cases he : b = h.now
    · subst b
      simp only [excess, ↓reduceIte, Nat.add_zero, (binary_losses s f d h).1]
    · have ho : b = !h.now := by cases hb : h.now <;> cases b <;> simp_all
      rw [(show excess s f d (some b) h.now = (s-f)^d by simp [excess, he]), ho,
        (binary_losses s f d h).2, parity_gap s f d hs]

/-- No restriction on how the action was computed. It must be the same
for all possible continuations of the particular exposed history h. -/
theorem sealed_exact (s f d : Nat) (hs : f ≤ s) (h : History) (p : History → Option Bool)
    (hp : ∀ k, rewind d k = h → p k = p (hold d h)) :
    tree s f d h (fun k => miss (p k) k.now) =
      wrong s f d + excess s f d (p (hold d h)) h.now := by
  rw [tree_congr s f d h _ (fun k => miss (p (hold d h)) k.now)
       (fun k hk => congrArg (fun a => miss a k.now) (hp k hk))]
  exact fixed_exact s f d hs h _

theorem sealed_floor (s f d : Nat) (hs : f ≤ s) (h : History) (p : History → Option Bool)
    (hp : ∀ k, rewind d k = h → p k = p (hold d h)) :
    wrong s f d ≤ tree s f d h (fun k => miss (p k) k.now) := by
  rw [sealed_exact s f d hs h p hp]
  exact Nat.le_add_right ..

theorem prefix_exact (s f d : Nat) (hs : f ≤ s) (h : History) (p : History → Option Bool) :
    tree s f d h (fun k => miss (p (rewind d k)) k.now) =
      wrong s f d + excess s f d (p h) h.now := by
  rw [tree_congr s f d h _ (fun k => miss (p h) k.now)
       (fun k hk => congrArg (fun a => miss (p a) k.now) hk)]
  exact fixed_exact s f d hs h _

theorem prefix_floor (s f d : Nat) (hs : f ≤ s) (h : History) (p : History → Option Bool) :
    wrong s f d ≤ tree s f d h (fun k => miss (p (rewind d k)) k.now) := by
  rw [prefix_exact s f d hs h p]
  exact Nat.le_add_right ..

theorem attain (s f d : Nat) (h : History) :
    tree s f d h (fun k => miss (some (rewind d k).now) k.now) = wrong s f d := by
  rw [tree_congr s f d h _ (fun k => miss (some h.now) k.now)
       (fun k hk => congrArg (fun a => miss (some a.now) k.now) hk)]
  exact (binary_losses s f d h).1

/-- First remove the innovations after the decision target; split the
remainder at the observation timestamp. -/
theorem horizon_split (s f H t d : Nat) (hd : d ≤ t) (ht : t ≤ H)
    (h : History) (p : History → Option Bool) :
    tree s f H h (fun k => miss (p (rewind (H-t+d) k)) (rewind (H-t) k).now) =
      (s+f)^(H-t) * tree s f (t-d) h
        (fun u => tree s f d u (fun k => miss (p (rewind d k)) k.now)) := by
  have marginal := tree_omit s f t (H-t) h (fun k => miss (p (rewind d k)) k.now)
  rw [Nat.add_sub_of_le ht] at marginal
  have cut := tree_split s f (t-d) d h (fun k => miss (p (rewind d k)) k.now)
  rw [Nat.sub_add_cancel hd] at cut
  simp only [rewind_add]
  rw [marginal, cut]

/-- Exact regret against the best delayed predictor on a full horizon.
Each prefix can use its own controller output and all the older history.
The suffix after t is integrated out, including at t = 0 or t = H. -/
theorem horizon_exact (s f H t d : Nat) (hs : f ≤ s) (hd : d ≤ t) (ht : t ≤ H)
    (h : History) (p : History → Option Bool) :
    tree s f H h (fun k => miss (p (rewind (H-t+d) k)) (rewind (H-t) k).now) =
      (s+f)^(H-d) * wrong s f d +
      (s+f)^(H-t) * tree s f (t-d) h (fun u => excess s f d (p u) u.now) := by
  rw [horizon_split s f H t d hd ht]
  simp only [prefix_exact s f d hs]
  rw [tree_add _ _ _ _ (fun _ => wrong s f d) (fun u => excess s f d (p u) u.now),
    tree_const, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, show H-t+(t-d) = H-d by omega]

theorem horizon_floor (s f H t d : Nat) (hs : f ≤ s) (hd : d ≤ t) (ht : t ≤ H)
    (h : History) (p : History → Option Bool) :
    (s+f)^(H-d) * wrong s f d ≤
      tree s f H h (fun k => miss (p (rewind (H-t+d) k)) (rewind (H-t) k).now) := by
  rw [horizon_exact s f H t d hs hd ht]
  exact Nat.le_add_right ..

theorem horizon_attain (s f H t d : Nat) (hd : d ≤ t) (ht : t ≤ H) (h : History) :
    tree s f H h (fun k => miss (some (rewind (H-t+d) k).now) (rewind (H-t) k).now) =
      (s+f)^(H-d) * wrong s f d := by
  rw [horizon_split s f H t d hd ht h (fun u => some u.now)]
  simp only [attain, tree_const]
  rw [← Nat.mul_assoc, ← Nat.pow_add, show H-t+(t-d) = H-d by omega]

/-- Adding k hidden transitions has a precise price in miss mass. -/
theorem wrong_add (s f d k : Nat) (hs : f ≤ s) :
    wrong s f (d+k) = (s+f)^k * wrong s f d + (s-f)^d * wrong s f k := by
  induction k with
  | zero =>
    rw [Nat.add_zero, Nat.pow_zero, Nat.one_mul, show wrong s f 0 = 0 from rfl,
        Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, wrong_step s f _ hs, ih, Nat.pow_succ, wrong_step s f k hs,
      Nat.pow_add]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem wrong_pos (s f d : Nat) (hf : 0 < f) (hs : f ≤ s) (hd : 0 < d) :
    0 < wrong s f d := by
  cases d with
  | zero => omega
  | succ d =>
    induction d with
    | zero =>
      rw [wrong_step s f 0 hs, Nat.pow_zero, Nat.mul_one]
      omega
    | succ d ih =>
      rw [wrong_step s f (d+1) hs]
      exact Nat.add_pos_left (Nat.mul_pos (by omega) (ih (Nat.succ_pos _))) _

/-- Put both ages over the same mass (s+f)^H, as on the full event tree. -/
theorem scaled_gap (s f H d e : Nat) (hs : f ≤ s) (hde : d ≤ e) (he : e ≤ H) :
    (s+f)^(H-e) * wrong s f e = (s+f)^(H-d) * wrong s f d +
      (s+f)^(H-e) * ((s-f)^d * wrong s f (e-d)) := by
  have add := wrong_add s f d (e-d) hs
  rw [Nat.add_sub_of_le hde] at add
  rw [add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, show H-e+(e-d) = H-d by omega]

theorem scaled_mono (s f H d e : Nat) (hs : f ≤ s) (hde : d ≤ e) (he : e ≤ H) :
    (s+f)^(H-d) * wrong s f d ≤ (s+f)^(H-e) * wrong s f e := by
  rw [scaled_gap s f H d e hs hde he]
  exact Nat.le_add_right ..

theorem scaled_strict (s f H d e : Nat) (hf : 0 < f) (hs : f < s)
    (hde : d < e) (he : e ≤ H) :
    (s+f)^(H-d) * wrong s f d < (s+f)^(H-e) * wrong s f e := by
  rw [scaled_gap s f H d e (Nat.le_of_lt hs) (Nat.le_of_lt hde) he]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos
    (Nat.pow_pos (by omega)) (wrong_pos s f _ hf (Nat.le_of_lt hs) (by omega))))

theorem risk_mono (s f d e : Nat) (hs : f ≤ s) (hde : d ≤ e) :
    (s+f)^e * wrong s f d ≤ (s+f)^d * wrong s f e := by
  simpa only [Nat.add_sub_cancel, Nat.add_sub_cancel_left] using
    scaled_mono s f (d+e) d e hs hde (by omega)

theorem risk_strict (s f d e : Nat) (hf : 0 < f) (hs : f < s) (hde : d < e) :
    (s+f)^e * wrong s f d < (s+f)^d * wrong s f e := by
  simpa only [Nat.add_sub_cancel, Nat.add_sub_cancel_left] using
    scaled_strict s f (d+e) d e hf hs hde (by omega)

theorem unique_optimum (s f d : Nat) (hs : f < s) (h : History) (a : Option Bool) :
    tree s f d h (fun k => miss a k.now) = wrong s f d ↔ a = some h.now := by
  rw [fixed_exact s f d (Nat.le_of_lt hs)]
  have pos : 0 < (s-f)^d := Nat.pow_pos (by omega)
  cases a with
  | none =>
    simp only [excess, parity_gap s f d (Nat.le_of_lt hs), reduceCtorEq, iff_false]
    omega
  | some b =>
    simp only [excess, Option.some.injEq]
    split <;> simp_all [Nat.ne_of_gt pos]

/-- At fair switching every strictly positive age loses half the mass. -/
theorem fair (s d : Nat) : 2 * wrong s s (d+1) = (s+s)^(d+1) := by
  simpa only [Nat.sub_self, Nat.pow_succ 0, Nat.mul_zero, Nat.add_zero] using
    wrong_formula s s (d+1) (Nat.le_refl s)

theorem frozen (s d : Nat) : wrong s 0 d = 0 := by
  have h := wrong_formula s 0 d (Nat.zero_le s)
  simp only [Nat.sub_zero, Nat.add_zero] at h
  omega

/-- With a quarter chance of switching, optimal risk is (1 - 2^(-d))/2. -/
theorem quarter (d : Nat) : 2 * wrong 3 1 d + 2^d = 4^d := wrong_formula 3 1 d (by decide)

/-- The entire observable, including timing and silence, agrees on
continuations with the same exposed prefix. -/
def Sealed {α : Type} (d : Nat) (obs : History → α) : Prop :=
  ∀ k l, rewind d k = rewind d l → obs k = obs l

theorem factors {α : Type} (d : Nat) (obs : History → α) :
    Sealed d obs ↔ ∃ view : History → α, ∀ k, obs k = view (rewind d k) := by
  constructor
  · intro h
    exact ⟨fun u => obs (hold d u), fun k => h k _ (rewind_hold d _).symm⟩
  · rintro ⟨view, eq⟩ k l hk
    rw [eq k, eq l, hk]

/-- Each reporter can encode the entire history available at its timestamp.
Include timestamps in the index or payload. Other side inputs may be fixed. -/
theorem mixed_sealed {ι α : Type} (d : Nat) (age : ι → Nat) (signal : ι → History → α)
    (ha : ∀ i, d ≤ age i) : Sealed d (fun k i => signal i (rewind (age i) k)) := by
  intro k l e
  funext i
  dsimp only
  rw [← Nat.add_sub_of_le (ha i), rewind_add, rewind_add, e]

/-- A controller with arbitrary internal computations and an arbitrary
route menu is covered after mapping each route to the link used here. -/
theorem observation_floor {α β : Type} (s f H t d : Nat) (hs : f ≤ s)
    (hd : d ≤ t) (ht : t ≤ H) (h : History) (obs : History → α)
    (choose : α → β) (port : β → Option Bool) (safe : Sealed (H-t+d) obs) :
    (s+f)^(H-d) * wrong s f d ≤
      tree s f H h (fun k => miss (port (choose (obs k))) (rewind (H-t) k).now) := by
  obtain ⟨view, eq⟩ := (factors _ _).mp safe
  simp only [eq]
  exact horizon_floor _ _ _ _ _ hs hd ht h (fun u => port (choose (view u)))

/-- A decoder recovering a more recent state from a correlated proxy
strictly improves on every policy confined to the older prefix. -/
theorem proxy_strict {α : Type} (s f H t d e : Nat) (hf : 0 < f) (hs : f < s)
    (de : d < e) (et : e ≤ t) (ht : t ≤ H) (h : History)
    (proxy : History → α) (decode : α → Bool)
    (read : ∀ k, decode (proxy k) = (rewind (H-t+d) k).now)
    (p : History → Option Bool) (safe : Sealed (H-t+e) p) :
    tree s f H h (fun k => miss (some (decode (proxy k))) (rewind (H-t) k).now) <
      tree s f H h (fun k => miss (p k) (rewind (H-t) k).now) := by
  simp only [read, horizon_attain s f H t d (by omega) ht]
  exact Nat.lt_of_lt_of_le (scaled_strict s f H d e hf hs de (by omega))
    (observation_floor s f H t e (Nat.le_of_lt hs) et ht h p id id safe)

/-- Independent finite private randomness. Repeat a seed to give it
an integer weight. Each seed is paired with the same full tree. -/
def lottery {σ : Type} (seeds : List σ) (g : σ → Nat) : Nat := (seeds.map g).sum

theorem lottery_const {σ : Type} (seeds : List σ) (c : Nat) :
    lottery seeds (fun _ => c) = seeds.length * c := by
  induction seeds with
  | nil => simp [lottery]
  | cons z zs ih =>
    simp only [lottery, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

theorem lottery_add {σ : Type} (seeds : List σ) (g j : σ → Nat) :
    lottery seeds (fun z => g z + j z) = lottery seeds g + lottery seeds j := by
  induction seeds with
  | nil => rfl
  | cons z zs ih =>
    simp only [lottery, List.map_cons, List.sum_cons] at *
    omega

theorem lottery_scale {σ : Type} (seeds : List σ) (c : Nat) (g : σ → Nat) :
    lottery seeds (fun z => c * g z) = c * lottery seeds g := by
  induction seeds with
  | nil => simp [lottery]
  | cons z zs ih =>
    simp only [lottery, List.map_cons, List.sum_cons, Nat.mul_add] at *
    rw [ih]

theorem lottery_lt {σ : Type} (seeds : List σ) (ne : seeds ≠ []) (g j : σ → Nat)
    (lt : ∀ z, g z < j z) : lottery seeds g < lottery seeds j := by
  induction seeds with
  | nil => contradiction
  | cons z zs ih =>
    have hb : lottery zs g ≤ lottery zs j := by
      by_cases e : zs = []
      · rw [e]; exact Nat.le_refl _
      exact Nat.le_of_lt (ih e)
    exact Nat.add_lt_add_of_lt_of_le (lt z) hb

/-- The randomized rule pays the same irreducible loss plus its
seed-averaged regret, in units of the full product law. -/
theorem lottery_exact {σ : Type} (s f H t d : Nat) (hs : f ≤ s) (hd : d ≤ t)
    (ht : t ≤ H) (h : History) (seeds : List σ) (p : σ → History → Option Bool) :
    lottery seeds (fun z => tree s f H h
      (fun k => miss (p z (rewind (H-t+d) k)) (rewind (H-t) k).now)) =
      seeds.length * ((s+f)^(H-d) * wrong s f d) +
      (s+f)^(H-t) * lottery seeds (fun z =>
        tree s f (t-d) h (fun u => excess s f d (p z u) u.now)) := by
  simp only [horizon_exact s f H t d hs hd ht, lottery_add, lottery_const, lottery_scale]

end Forecast

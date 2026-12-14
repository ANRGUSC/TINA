import Sea.StrictForecast

/-!
# Independent private seeds and negatively correlated channels

Repeating a seed assigns it an integer weight. Each seed fixes the
entire strategy before the innovations are generated. Pooled cost uses
the ratio of the two totals across both seeds and channel realizations.
-/
namespace Forecast

theorem lottery_drops {σ : Type} (s f n k : Nat) (hf : 0 < f) (hs : f < s)
    (h : History) (seeds : List σ) (ne : seeds ≠ []) (p : σ → Strategy)
    (long : k+2 ≤ n) (old : ∀ z, ∃ j, 2 ≤ j ∧ j ≤ n ∧ BlindAt (p z) j) :
    seeds.length * queueMass s f n h ack (Routing.drops k) <
      lottery seeds (fun z => queueMass s f n h (p z) (Routing.drops k)) := by
  rw [← lottery_const]
  apply lottery_lt _ ne
  intro z
  obtain ⟨j, early, late, blind⟩ := old z
  exact drops_strict s f k hf hs (p z) n j h early late long blind

/-- Cross-multiply before summing. The blind slot may depend on the seed. -/
theorem lottery_pooled {σ : Type} (s f n k : Nat) (hf : 0 < f) (hs : f < s)
    (h : History) (seeds : List σ) (ne : seeds ≠ []) (p : σ → Strategy)
    (act : ∀ z, Active (p z)) (old : ∀ z, ∃ j, 2 ≤ j ∧ j ≤ n+1 ∧ BlindAt (p z) j) :
    queueMass s f n h ack (Routing.attempts k) *
        lottery seeds (fun z => queueMass s f n h (p z) (Routing.delivered k)) <
      lottery seeds (fun z => queueMass s f n h (p z) (Routing.attempts k)) *
        queueMass s f n h ack (Routing.delivered k) := by
  rw [Nat.mul_comm (lottery seeds (fun z => queueMass s f n h (p z) (Routing.attempts k))),
    ← lottery_scale, ← lottery_scale]
  apply lottery_lt _ ne
  intro z
  obtain ⟨j, early, late, blind⟩ := old z
  rw [Nat.mul_comm (queueMass s f n h ack (Routing.delivered k))]
  exact pooled_strict s f n k hf hs h (p z) (act z) j early late blind

/-- Interchanging flip and stay complements the parity of the number of
flips exactly on odd horizons. This is an identity of transition masses. -/
theorem reverse_parity (s f d : Nat) :
    parity s f d = if d % 2 = 0 then parity f s d else (parity f s d).swap := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [parity, ih]
    by_cases e : d % 2 = 0
    · have o : (d+1) % 2 ≠ 0 := by omega
      simp only [e, o, ↓reduceIte, Prod.swap, Nat.add_comm]
    · have z : (d+1) % 2 = 0 := by omega
      simp only [e, z, ↓reduceIte, Prod.swap, Nat.add_comm]

/-- When a flip is more likely, extrapolate by alternating d times. -/
def invertOdd (d : Nat) (b : Bool) : Bool := if d % 2 = 0 then b else !b

theorem reversing_losses (s f d : Nat) (h : History) :
    tree s f d h (fun k => miss (some (invertOdd d h.now)) k.now) = wrong f s d ∧
    tree s f d h (fun k => miss (some (!(invertOdd d h.now))) k.now) = right f s d := by
  have hw : wrong s f d = if d % 2 = 0 then wrong f s d else right f s d := by
    unfold wrong right
    rw [reverse_parity s f d]
    split <;> rfl
  have hr : right s f d = if d % 2 = 0 then right f s d else wrong f s d := by
    unfold wrong right
    rw [reverse_parity s f d]
    split <;> rfl
  have pair := binary_losses s f d h
  by_cases e : d % 2 = 0
  · simpa only [invertOdd, e, ↓reduceIte, hw, hr] using pair
  · simpa only [invertOdd, e, ↓reduceIte, Bool.not_not, hw, hr] using And.symm pair

theorem reversing_exact (s f d : Nat) (hf : s ≤ f) (h : History) (a : Option Bool) :
    tree s f d h (fun k => miss a k.now) =
      wrong f s d + excess f s d a (invertOdd d h.now) := by
  cases a with
  | none =>
    simp only [miss, reduceCtorEq, ↓reduceIte, tree_mass, excess, parity_total, Nat.add_comm s f]
  | some b =>
    by_cases e : b = invertOdd d h.now
    · subst b
      simp only [excess, ↓reduceIte, Nat.add_zero, (reversing_losses s f d h).1]
    · have other : b = !(invertOdd d h.now) := by
        cases hb : invertOdd d h.now <;> cases b <;> simp_all
      rw [show excess f s d (some b) (invertOdd d h.now) = (f-s)^d by simp [excess, e],
        other, (reversing_losses s f d h).2, parity_gap f s d hf]

theorem reversing_prefix (s f d : Nat) (hf : s ≤ f) (h : History)
    (p : History → Option Bool) :
    tree s f d h (fun k => miss (p (rewind d k)) k.now) =
      wrong f s d + excess f s d (p h) (invertOdd d h.now) := by
  rw [tree_congr s f d h _ (fun k => miss (p h) k.now)
       (fun k hk => congrArg (fun a => miss (p a) k.now) hk)]
  exact reversing_exact s f d hf h _

/-- Full-horizon exact regret for a chain with negative lag-one correlation.
The optimal action reverses the sign exactly when the sample age is odd. -/
theorem reversing_horizon (s f H t d : Nat) (hf : s ≤ f) (hd : d ≤ t) (ht : t ≤ H)
    (h : History) (p : History → Option Bool) :
    tree s f H h (fun k => miss (p (rewind (H-t+d) k)) (rewind (H-t) k).now) =
      (s+f)^(H-d) * wrong f s d +
      (s+f)^(H-t) * tree s f (t-d) h (fun u => excess f s d (p u) (invertOdd d u.now)) := by
  rw [horizon_split s f H t d hd ht]
  simp only [reversing_prefix s f d hf]
  rw [tree_add _ _ _ _ (fun _ => wrong f s d)
    (fun u => excess f s d (p u) (invertOdd d u.now)), tree_const, Nat.mul_add,
    ← Nat.mul_assoc, ← Nat.pow_add, show H-t+(t-d) = H-d by omega]

/-- Optimal link for all nonnegative weights, including deterministic
alternation, a frozen chain, and fair switching. -/
def predict (s f d : Nat) (b : Bool) : Bool :=
  if f ≤ s then b else invertOdd d b

theorem universal_formula (s f d : Nat) :
    2 * wrong (max s f) (min s f) d + (max s f - min s f)^d = (s+f)^d := by
  rw [wrong_formula _ _ _ (by omega), show max s f + min s f = s+f by omega]

theorem universal_horizon (s f H t d : Nat) (hd : d ≤ t) (ht : t ≤ H)
    (h : History) (p : History → Option Bool) :
    tree s f H h (fun k => miss (p (rewind (H-t+d) k)) (rewind (H-t) k).now) =
      (s+f)^(H-d) * wrong (max s f) (min s f) d +
      (s+f)^(H-t) * tree s f (t-d) h
        (fun u => excess (max s f) (min s f) d (p u) (predict s f d u.now)) := by
  by_cases e : f ≤ s
  · simp only [predict, e, ↓reduceIte, Nat.max_eq_left e, Nat.min_eq_right e]
    exact horizon_exact s f H t d e hd ht h p
  · have le : s ≤ f := by omega
    simp only [predict, e, ↓reduceIte, Nat.max_eq_right le, Nat.min_eq_left le]
    exact reversing_horizon s f H t d le hd ht h p

theorem optimal_horizon (s f H t d : Nat) (hd : d ≤ t) (ht : t ≤ H)
    (h : History) (p : History → Option Bool) :
    tree s f H h (fun k => miss (some (predict s f d (rewind (H-t+d) k).now))
        (rewind (H-t) k).now) = (s+f)^(H-d) * wrong (max s f) (min s f) d ∧
    (s+f)^(H-d) * wrong (max s f) (min s f) d ≤
      tree s f H h (fun k => miss (p (rewind (H-t+d) k)) (rewind (H-t) k).now) := by
  constructor
  · rw [universal_horizon s f H t d hd ht h (fun u => some (predict s f d u.now))]
    simp only [excess, ↓reduceIte, tree_const, Nat.mul_zero, Nat.add_zero]
  · rw [universal_horizon s f H t d hd ht h p]
    exact Nat.le_add_right ..

end Forecast

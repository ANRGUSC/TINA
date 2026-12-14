import Sea.Epoch

/-!
# Queue-only routing through an arbitrary number of unit-buffer relays

A setup loses the current offer. When any exit works and the same mask
continues, the sender pays for leaving each full relay at most once.
The potential counts blocked relays that are empty or still installed.
-/

namespace Routing.Epoch

variable {n : Nat}

/-- Prefer the installed lane on ties, then the first empty lane in index order.
No exit bit is read. A full vector leaves the current lane installed. -/
def g (q : Mask n) (b : Fin n) : Fin n :=
  if q b then ((List.finRange n).find? (fun i => !q i)).getD b else b

theorem g_stay {q : Mask n} {b : Fin n} (hb : q b = false) : g q b = b := by
  simp [g, hb]

theorem g_empty (q : Mask n) (b : Fin n) (h : ∃ i, q i = false) : q (g q b) = false := by
  by_cases hb : q b = false
  · rwa [g_stay hb]
  obtain ⟨i, hi⟩ := h
  have hm : i ∈ List.finRange n := by simp [List.finRange, List.mem_ofFn]
  cases hf : (List.finRange n).find? (fun j => !q j) with
  | none => exact False.elim ((List.find?_eq_none.mp hf i hm) (by simp [hi]))
  | some j =>
    have hj : q j = false := by simpa using List.find?_some hf
    simp [g, (Bool.not_eq_false _).mp hb, hf, hj]

/-- If the installed queue is full, either setup or rejection costs one.
An empty installed queue always admits the offer. -/
theorem g_loss (X : Mask n) (s : State n) :
    (slot s ⟨g s.q s.old, X⟩).loss = s.loss + (s.q s.old).toNat := by
  rw [slot_loss]
  by_cases h : s.old = g s.q s.old
  · rw [if_pos h]
    simp only
    rw [← h]
  · have hb : s.q s.old = true :=
      (Bool.not_eq_false _).mp (fun he => h (g_stay he).symm)
    rw [if_neg h, hb]
    rfl

/-- After service all live queues are empty. -/
def Compatible (X q : Mask n) : Prop := ∀ i, X i = true → q i = false

theorem slot_compatible (s : State n) (e : Event n) : Compatible e.live (slot s e).q := by
  intro i hi
  simp [slot, hi]

theorem Compatible.pop_bound {X q : Mask n} (h : Compatible X q) : pop X + pop q ≤ n := by
  have aux (l : List (Fin n)) : l.countP X + l.countP q ≤ l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      cases hi : X i with
      | true => simp [List.countP_cons, hi, h i hi]; omega
      | false => cases hj : q i <;> simp [List.countP_cons, hi, hj] <;> omega
  simpa only [List.length_finRange] using aux (List.finRange n)

theorem pop_eq_zero_iff (X : Mask n) : pop X = 0 ↔ X = fun _ => false := by
  constructor
  · intro h
    funext i
    exact Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h i (by simp [List.finRange, List.mem_ofFn]))
  · intro h
    rw [h, pop_zero]

/-- On a nonempty mask, subtract only the occupied lanes already left behind.
The all-dead mask has a separate accounting identity. -/
def potential (X : Mask n) (s : State n) : Nat :=
  if pop X = 0 then 0 else n - pop X + (s.q s.old).toNat - pop s.q

theorem potential_le (X : Mask n) (s : State n) : potential X s ≤ n - pop X := by
  have h : (s.q s.old).toNat ≤ pop s.q := by
    cases hb : s.q s.old with
    | false => simp
    | true =>
      exact List.countP_pos_iff.mpr ⟨s.old, by simp [List.finRange, List.mem_ofFn], hb⟩
  unfold potential
  split <;> omega

theorem flag_le_potential (X : Mask n) (s : State n) (hx : 0 < pop X)
    (hc : Compatible X s.q) :
    (s.q s.old).toNat ≤ potential X s := by
  have := hc.pop_bound
  rw [potential, if_neg (Nat.ne_of_gt hx)]
  omega

theorem potential_start (X : Mask n) (b : Fin n) (hx : 0 < pop X) :
    potential X (start b) = n - pop X := by
  simp [potential, start, Nat.ne_of_gt hx]

/-- An arbitrary tie choice works. Staying on an empty installed lane
preserves the potential even when this slot newly fills it. A switch
leaves a full blocked lane behind and consumes exactly one unit. -/
theorem slot_spends {s : State n} {e : Event n} (hx : 0 < pop e.live)
    (hc : Compatible e.live s.q) (hs : s.q s.old = false → e.lane = s.old)
    (he : s.q e.lane = false) :
    (slot s e).loss + potential e.live (slot s e) = s.loss + potential e.live s := by
  have hm (i : Fin n) : (s.q i && !e.live i) = s.q i := by
    cases hi : e.live i with
    | true => simp [hc i hi]
    | false => simp
  have hb := hc.pop_bound
  rw [slot_loss]
  simp only [potential, if_neg (Nat.ne_of_gt hx)]
  change s.loss + _ + (n - pop e.live + ((slot s e).q e.lane).toNat - pop (slot s e).q) = _
  by_cases h : s.old = e.lane
  · rw [if_pos h, he, h]
    cases hi : e.live e.lane with
    | true =>
      have hq : (slot s e).q = s.q := by
        funext i
        by_cases h' : i = e.lane
        · simp [slot, h', hi, he]
        · simpa [slot, admitted, fill, h, h'] using hm i
      rw [hq]
      simp
    | false =>
      have hq : (slot s e).q = fill s.q e.lane := by
        funext i
        by_cases h' : i = e.lane
        · simp [slot, admitted, fill, h, h', hi]
        · simpa [slot, admitted, fill, h, h'] using hm i
      have hp := pop_fill s.q e.lane
      rw [he] at hp
      rw [hq, he]
      have hf : fill s.q e.lane e.lane = true := by simp [fill]
      rw [hf]
      simp at hp ⊢
      omega
  · have hq : (slot s e).q = s.q := by
      funext i
      simpa [slot, admitted, h] using hm i
    have ho : s.q s.old = true :=
      (Bool.not_eq_false _).mp (fun ho => h (hs ho).symm)
    rw [if_neg h, hq, he, ho]
    simp
    omega

/-- Recompute the decision from the observed queues before every slot. -/
def walk (X : Mask n) (s : State n) : Nat → State n
  | 0 => s
  | k+1 => walk X (slot s ⟨g s.q s.old, X⟩) k

/-- The event trace is induced by the sender. The mask enters only in service. -/
def decisions (X : Mask n) (s : State n) : Nat → List (Event n)
  | 0 => []
  | k+1 =>
    let e := (⟨g s.q s.old, X⟩ : Event n)
    e :: decisions X (slot s e) k

theorem walk_trace (X : Mask n) (s : State n) (k : Nat) :
    walk X s k = run s (decisions X s k) ∧ (decisions X s k).length = k := by
  induction k generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hs, hk⟩ := ih (slot s ⟨g s.q s.old, X⟩)
    exact ⟨hs, congrArg Nat.succ hk⟩

theorem walk_add (X : Mask n) (s : State n) (k l : Nat) :
    walk X s (k+l) = walk X (walk X s k) l := by
  induction k generalizing s with
  | zero => simp [walk]
  | succ k ih => rw [Nat.succ_add, walk, walk, ih]

theorem walk_compatible (X : Mask n) (s : State n) {k : Nat} (hk : 0 < k) :
    Compatible X (walk X s k).q := by
  cases k with
  | zero => omega
  | succ k =>
    rw [walk_add]
    exact slot_compatible (walk X s k) ⟨_, X⟩

theorem walk_limits (X : Mask n) (s : State n) (k : Nat) :
    s.loss ≤ (walk X s k).loss ∧ (walk X s k).loss ≤ s.loss + k := by
  induction k generalizing s with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ k ih =>
    have h := ih (slot s ⟨g s.q s.old, X⟩)
    have := Bool.toNat_le (s.q s.old)
    rw [g_loss] at h
    rw [walk]
    omega

/-- The initial unit of loss can occur only at a full installed lane. -/
theorem walk_first (X : Mask n) (s : State n) {k : Nat} (hk : 0 < k) :
    (walk X s k).loss + 1 ≤ s.loss + k + (s.q s.old).toNat := by
  cases k with
  | zero => omega
  | succ k =>
    have h := (walk_limits X (slot s ⟨g s.q s.old, X⟩) k).2
    rw [g_loss] at h
    rw [walk]
    omega

/-- The same nonempty mask can persist through any number of epoch boundaries. -/
theorem walk_spends (X : Mask n) (s : State n) (k : Nat) (hx : 0 < pop X)
    (hc : Compatible X s.q) :
    (walk X s k).loss + potential X (walk X s k) = s.loss + potential X s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    obtain ⟨i, _, hi⟩ := List.countP_pos_iff.mp hx
    let e : Event n := ⟨g s.q s.old, X⟩
    rw [walk, ih _ (slot_compatible s e)]
    exact slot_spends (e := e) hx hc g_stay (g_empty s.q s.old ⟨i, hc i hi⟩)

/-- On an all-dead stretch, a slot either loses an offer or fills one buffer. -/
theorem walk_dead (X : Mask n) (s : State n) (k : Nat) (hx : pop X = 0) :
    (walk X s k).loss + pop (walk X s k).q = s.loss + pop s.q + k := by
  rw [(pop_eq_zero_iff X).mp hx]
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    let e : Event n := ⟨g s.q s.old, fun _ => false⟩
    have h := (slot_balance s e).1
    have hd : (slot s e).delivered = s.delivered := by simp [e, slot]
    rw [hd] at h
    rw [walk, ih]
    unfold e at h
    omega

/-- Incoming occupancy need not respect the new mask. After one slot,
all live queues have emptied. Only this first slot needs the extra unit. -/
theorem walk_redraw_flag (X : Mask n) (s : State n) (k : Nat) (hx : 0 < pop X) :
    (walk X s k).loss + potential X (walk X s k) ≤ s.loss + (n - pop X) + (s.q s.old).toNat := by
  cases k with
  | zero =>
    rw [walk]
    have := potential_le X s
    omega
  | succ k =>
    let e : Event n := ⟨g s.q s.old, X⟩
    rw [walk, walk_spends _ _ _ hx (slot_compatible s e)]
    have h : (slot s e).loss = s.loss + (s.q s.old).toNat := g_loss X s
    have h' := potential_le X (slot s e)
    omega

theorem walk_redraw (X : Mask n) (s : State n) (k : Nat) (hx : 0 < pop X) :
    (walk X s k).loss + potential X (walk X s k) ≤ s.loss + (n - pop X + 1) := by
  have := walk_redraw_flag X s k hx
  have := Bool.toNat_le (s.q s.old)
  omega

theorem walk_loss (X : Mask n) (s : State n) (k : Nat) (hx : 0 < pop X) :
    (walk X s k).loss ≤ s.loss + n := by
  have := walk_redraw X s k hx
  have := pop_le X
  omega

/-- With initially empty queues there is no first-slot surcharge. -/
theorem walk_start (X : Mask n) (b : Fin n) (k : Nat) (hx : 0 < pop X) :
    (walk X (start b) k).loss + potential X (walk X (start b) k) = n - pop X := by
  rw [walk_spends _ _ _ hx (fun _ _ => rfl), potential_start _ _ hx]
  simp [State.loss, start]

end Routing.Epoch

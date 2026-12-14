import Sea.Relays

/-!
The first m assignments are indistinguishable across the two possible
outages. After m we allow even a perfect revelation and an arbitrary
state-dependent continuation, subject only to a common packet count.
-/

namespace Relay.Delay
open Side

def branch (pre : List Side) (post : Trace) : Trace := fun i => pre ++ post i

def revealed (r : Nat) : Trace
  | A => List.replicate r B
  | B => List.replicate r A

def lengthIs (tr : Trace) (n : Nat) : Prop := ∀ i, (tr i).length = n

def wins (K a b n : Nat) (tr : Trace) : Prop :=
  let f := total K a b (fresh K n)
  let s := total K a b tr
  0 < s State.delivered ∧ 0 < f State.delivered ∧
  f State.dropped < s State.dropped ∧
  f State.attempts * s State.delivered < f State.delivered * s State.attempts

theorem suffix_length (r : Nat) : lengthIs (revealed r) r := by
  intro i
  cases i <;> simp [revealed]

theorem branch_length {pre : List Side} {post : Trace} {r : Nat} (hp : lengthIs post r) :
    lengthIs (branch pre post) (pre.length + r) := by
  intro i
  simp [branch,hp i]

/-- Revelation can attain the loss of the common prefix, never improve on it. -/
theorem prefix_bound (K a b : Nat) (pre : List Side) (post : Trace) :
    total K a b (stale pre) State.dropped ≤
    total K a b (branch pre post) State.dropped := by
  have more (i : Side) :
      (finish K i pre).dropped ≤ (finish K i (pre ++ post i)).dropped := by
    rw [(finish_counts K i _).2.2.1, (finish_counts K i _).2.2.1, List.count_append]
    omega
  exact Nat.add_le_add (Nat.mul_le_mul_left a (more A)) (Nat.mul_le_mul_left b (more B))

theorem reveal_exact (K a b r : Nat) (pre : List Side) :
    total K a b (branch pre (revealed r)) State.dropped =
    total K a b (stale pre) State.dropped := by
  have same (i : Side) :
      (finish K i (pre ++ revealed r i)).dropped = (finish K i pre).dropped := by
    rw [(finish_counts K i _).2.2.1, (finish_counts K i _).2.2.1, List.count_append]
    cases i <;> simp [revealed, List.count_replicate]
  simp only [total, branch, stale, same]

theorem floor_attained (K a b m r : Nat) :
    (splitPlan K m).length = m ∧
    total K a b (branch (splitPlan K m) (revealed r)) State.dropped = a * (m - 2*K) := by
  rw [reveal_exact]
  exact sharp_losses K m a b

/-- The first assigned packet alone lower bounds the number of retries.
The bound uses n, not just the blind length. -/
theorem retry_bound {K a b n : Nat} (hK : 0 < K) (hab : a ≤ b)
    {pre : List Side} (hne : 0 < pre.length) {post : Trace}
    (hlen : lengthIs (branch pre post) n) :
    a*n ≤ total K a b (branch pre post) State.failed := by
  cases pre with
  | nil => simp at hne
  | cons c cs =>
    have e : (finish K c (branch (c :: cs) post c)).failed = n :=
      (first_blocked K hK c (cs ++ post c)).trans (hlen c)
    cases c with
    | A => unfold total; rw [e]; omega
    | B =>
      unfold total
      rw [e]
      exact Nat.le_trans (Nat.mul_le_mul_right n hab) (Nat.le_add_left _ _)

theorem weighted_balance {K a b n : Nat} (hK : 0 < K) (hn : 0 < n) (hw : 0 < a+b)
    {tr : Trace} (hlen : lengthIs tr n) :
    let s := total K a b tr
    0 < s State.delivered ∧
    s State.delivered + s State.dropped = (a+b)*n ∧
    s State.attempts = (a+b)*n + s State.delivered + s State.failed := by
  have each (i : Side) :
      let v := finish K i (tr i)
      0 < v.delivered ∧ v.delivered + v.dropped = n ∧ v.attempts = n + v.delivered + v.failed := by
    have e := finish_counts K i (tr i)
    have l := hlen i
    have h : (tr i).count i ≤ (tr i).length := List.count_le_length
    omega
  obtain ⟨u, v, w⟩ := each A
  obtain ⟨x, y, z⟩ := each B
  have pos : 0 < total K a b tr State.delivered := by
    unfold total
    by_cases h : 0 < b
    · exact Nat.lt_of_lt_of_le (Nat.mul_pos h x) (Nat.le_add_left _ _)
    · exact Nat.lt_of_lt_of_le (Nat.mul_pos (show 0 < a by omega) u) (Nat.le_add_right _ _)
  have e1 := congrArg (a * ·) v
  have e2 := congrArg (b * ·) y
  simp only [total, w, z, Nat.mul_add, Nat.add_mul] at e1 e2 pos ⊢
  omega

/-- Once the first action is shared, strict improvement on drops suffices
for strict improvement on pooled attempts per delivered packet. -/
theorem strict_of_drop {K a b n : Nat} (hK : 0 < K) (hab : a ≤ b) (hw : 0 < a+b)
    {pre : List Side} (hne : 0 < pre.length) {post : Trace}
    (hlen : lengthIs (branch pre post) n)
    (hd : 0 < total K a b (branch pre post) State.dropped) :
    wins K a b n (branch pre post) := by
  have hn : 0 < n := by
    have h := hlen A
    simp only [branch, List.length_append] at h
    omega
  obtain ⟨pos, bal, tx⟩ := weighted_balance (a:=a) (b:=b) hK hn hw hlen
  have hf := retry_bound hK hab hne hlen
  obtain ⟨d,y,_,t⟩ := fresh_totals K n a b hK
  let s := total K a b (branch pre post)
  let Y := (a+b)*n
  let L := (a+b+a)*n
  have small : s State.delivered < Y := by dsimp [s,Y]; omega
  have large : s State.delivered + L ≤ s State.attempts := by
    dsimp [s,L]; rw [Nat.add_mul (a+b) a]; omega
  have hl : 0 < L := Nat.mul_pos (by omega) hn
  refine ⟨pos, y.symm ▸ Nat.mul_pos hw hn, by rw [d]; exact hd, ?_⟩
  rw [y,t, show 2*(a+b)+a = (a+b)+(a+b+a) by omega, Nat.add_mul]
  calc
    (Y+L)*s State.delivered = Y*s State.delivered + s State.delivered*L := by
      rw [Nat.add_mul,Nat.mul_comm L]
    _ < Y*s State.delivered + Y*L := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right small hl) _
    _ = Y*(s State.delivered + L) := (Nat.mul_add ..).symm
    _ ≤ Y*s State.attempts := Nat.mul_le_mul_left Y large

/-- Exact universal threshold, including m=0, p=0 and an arbitrarily long
tail with full feedback. A counterpolicy attaining the floor proves necessity. -/
theorem both_iff (K a b m r : Nat) (hK : 0 < K) (hab : a ≤ b) (hw : 0 < a+b) :
    (∀ pre : List Side, pre.length = m → ∀ post : Trace, lengthIs post r →
       wins K a b (m+r) (branch pre post)) ↔ 0 < a ∧ 2*K < m := by
  constructor
  · intro all
    obtain ⟨l,e⟩ := floor_attained K a b m r
    have h := (all (splitPlan K m) l _ (suffix_length r)).2.2.1
    rw [(fresh_totals K (m+r) a b hK).1, e] at h
    have h' := Nat.pos_of_mul_pos_left h
    exact ⟨Nat.pos_of_mul_pos_right h, by omega⟩
  · rintro ⟨ha, hm⟩ pre hpre post hpost
    apply strict_of_drop hK hab hw (by omega) (hpre ▸ branch_length hpost)
    have h := stale_losses K a b hab pre
    have hb := prefix_bound K a b pre post
    have hpos : 0 < a * (pre.length - 2*K) := Nat.mul_pos ha (by omega)
    omega

/-- If the pre-feedback parent is pinned to A, only one buffer is available. -/
theorem pinned_iff (K a b m r : Nat) (hK : 0 < K) (hab : a ≤ b) (hw : 0 < a+b) :
    (∀ post : Trace, lengthIs post r →
       wins K a b (m+r) (branch (List.replicate m A) post)) ↔ 0 < a ∧ K < m := by
  have cost : total K a b (stale (List.replicate m A)) State.dropped = a * (m-K) := by
    have h := (stale_losses K a b hab (List.replicate m A)).1
    simpa [List.count_replicate] using h
  constructor
  · intro all
    have h := (all _ (suffix_length r)).2.2.1
    rw [(fresh_totals K (m+r) a b hK).1, reveal_exact, cost] at h
    have h' := Nat.pos_of_mul_pos_left h
    exact ⟨Nat.pos_of_mul_pos_right h, by omega⟩
  · rintro ⟨ha, hm⟩ post hl
    apply strict_of_drop hK hab hw (by simp; omega)
    · simpa using branch_length (pre:=List.replicate m A) hl
    · have h := prefix_bound K a b (List.replicate m A) post
      rw [cost] at h
      exact Nat.lt_of_lt_of_le (Nat.mul_pos ha (by omega)) h

/-- Concrete blind horizon 5, capacity 2, and one vulnerable world out of two. -/
theorem five_then_reveal (r : Nat) (pre : List Side) (h : pre.length = 5)
    (post : Trace) (hp : lengthIs post r) :
    wins 2 1 1 (5+r) (branch pre post) :=
  (both_iff 2 1 1 5 r (by decide) (by decide) (by decide)).2 (by decide) pre h post hp

end Relay.Delay

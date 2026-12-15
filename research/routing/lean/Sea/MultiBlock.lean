import Std

/-!
# Repeating an adaptive queue trial on a slower clock

The virtual controller starts every repetition at the same saved
queue. The physical queue keeps its actual residents. All the
statements about a trial concern whole masks of labelled relays.
-/

namespace Routing.MultiBlock

variable {I : Type}
abbrev Mask (I : Type) := I → Bool

/-- The first set is contained in the second. -/
def Inside (x y : Mask I) : Prop := ∀ i, x i = true → y i = true

/-- Every missing virtual resident will succeed on this mask. -/
def Enough (b v p : Mask I) : Prop :=
  ∀ i, v i = true → b i = true → p i = true

/-- Suppress offers to physically occupied labels. -/
def sent (p a : Mask I) : Mask I := fun i => a i && !p i

/-- b is the set of blocked exits. A resident retries automatically. -/
def step (b p a : Mask I) : Mask I := fun i => (p i || a i) && b i

/-- Recover the virtual report from the physical queue seen next slot. -/
def report (v a p' : Mask I) : Mask I := fun i => (v i || a i) && p' i

def merge (b p w : Mask I) : Mask I := fun i => (p i && b i) || w i

/-- One slot of observation requires no access to the mask. -/
theorem decode {b v p : Mask I} (ok : Enough b v p) (a : Mask I) :
    report v a (step b p (sent p a)) = step b v a ∧
    step b p (sent p a) = merge b p (step b v a) := by
  constructor <;> funext i <;> have h := ok i <;>
    cases eb : b i <;> cases ev : v i <;> cases ep : p i <;> cases ea : a i <;>
      simp_all [report, step, sent, merge]

/-- A nonempty decision tree. The continuation observes the whole
report and can depend on every earlier report through the subtree. -/
inductive Trial (I : Type) where
  | last (a : Mask I)
  | slot (a : Mask I) (next : Mask I → Trial I)

namespace Trial

def ideal (b v : Mask I) : Trial I → Mask I
  | .last a => step b v a
  | .slot a next => ideal b (step b v a) (next (step b v a))

def play (b v p : Mask I) : Trial I → Mask I × Mask I
  | .last a =>
    let p' := step b p (sent p a)
    (report v a p', p')
  | .slot a next =>
    let p' := step b p (sent p a)
    let v' := report v a p'
    play b v' p' (next v')

/-- Virtual residents on blocked exits persist through every slot. -/
theorem retain (b v : Mask I) (t : Trial I) : Enough b v (ideal b v t) := by
  induction t generalizing v with
  | last a =>
    intro i hv hb
    simp [ideal, step, hv, hb]
  | slot a next ih =>
    intro i hv hb
    exact ih (step b v a) (step b v a) i (by simp [step, hv, hb]) hb

private theorem nest {b p v w : Mask I} (ok : Enough b v w) :
    merge b (merge b p v) w = merge b p w := by
  funext i
  have h := ok i
  cases eb : b i <;> cases ep : p i <;> cases ev : v i <;> cases ew : w i <;>
    simp_all [merge]

/-- After a complete adaptive trial, its last decoded report agrees
with the virtual run. The physical queue consists exactly of that
report together with persistent blocked residents. -/
theorem replay {b v p : Mask I} (ok : Enough b v p) (t : Trial I) :
    play b v p t = (ideal b v t, merge b p (ideal b v t)) := by
  induction t generalizing v p with
  | last a =>
    obtain ⟨obs, post⟩ := decode ok a
    simp only [play, ideal, obs]
    rw [post]
  | slot a next ih =>
    obtain ⟨obs, post⟩ := decode ok a
    simp only [play, ideal, obs]
    rw [post]
    have enough : Enough b (step b v a) (merge b p (step b v a)) := by
      intro i h _
      simp [merge, h]
    rw [ih _ enough, nest (retain _ _ _)]

/-- Reuse the saved virtual queue and trial, keeping the physical queue. -/
def run (b v p : Mask I) (t : Trial I) : Nat → Mask I × Mask I
  | 0 => (v, p)
  | n+1 => play b v (run b v p t n).2 t

/-- A released virtual resident can be absent at the next repetition.
It must still be live, so repetitions on the same mask decode exactly. -/
theorem repeatTrial {b v p : Mask I} (ok : Enough b v p) (t : Trial I) (n : Nat) :
    run b v p t (n+1) = (ideal b v t, merge b p (ideal b v t)) := by
  induction n with
  | zero => exact replay ok t
  | succ n ih =>
    rw [run, ih]
    have enough : Enough b v (merge b p (ideal b v t)) := by
      intro i hv hb
      simp [merge, ok i hv hb, hb]
    rw [replay enough, nest (show Enough b (ideal b v t) (ideal b v t) from fun _ h _ => h)]

/-- Equality of every decoded observation along the adaptive path. -/
def faithful (b v p : Mask I) : Trial I → Prop
  | .last a => report v a (step b p (sent p a)) = step b v a
  | .slot a next =>
    let p' := step b p (sent p a)
    let v' := report v a p'
    v' = step b v a ∧ faithful b v' p' (next v')

theorem reports {b v p : Mask I} (ok : Enough b v p) (t : Trial I) : faithful b v p t := by
  induction t generalizing v p with
  | last a => exact (decode ok a).1
  | slot a next ih =>
    refine ⟨(decode ok a).1, ih _ ?_⟩
    intro i h _
    exact (Bool.and_eq_true_iff.mp h).2

/-- The last repeat on a new mask gives the correct full history,
even when the trials preceding the change added blocked residents.
Such additions only have to be excluded for the cost estimate. -/
theorem lastHistory {old v p : Mask I} (inc : Inside v p) (blocked : Inside p old)
    (t : Trial I) (b : Mask I) (before after : Nat) :
    faithful b v (run b v (run old v p t before).2 t after).2 t := by
  have preserved : Inside v (run old v p t before).2 := by
    cases before with
    | zero => exact inc
    | succ n =>
      rw [repeatTrial (show Enough old v p from fun i h _ => inc i h)]
      intro i hv
      simp [merge, inc i hv, blocked i (inc i hv)]
  apply reports
  cases after with
  | zero => exact fun i hv _ => preserved i hv
  | succ n =>
    rw [repeatTrial (show Enough b v (run old v p t before).2 from fun i h _ => preserved i h)]
    intro i hv hb
    simp [merge, preserved i hv, hb]

/-- With no new blocked admission on the old trial, every slot keeps
the same queues and makes the same admissions on both systems. -/
def quietSlot (b v p a : Mask I) : Prop :=
  step b v a = v ∧ step b p (sent p a) = p ∧ sent p a = sent v a

def quiet (b v p : Mask I) : Trial I → Prop
  | .last a => quietSlot b v p a
  | .slot a next => quietSlot b v p a ∧ quiet b v p (next v)

private theorem silent {b v p a : Mask I} (inc : Inside v p) (old : Inside p b)
    (stable : Enough b (step b v a) v) : quietSlot b v p a := by
  unfold quietSlot
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;>
    have h := inc i <;> have g := old i <;> have l := stable i <;>
      cases eb : b i <;> cases ep : p i <;> cases ev : v i <;> cases ea : a i <;>
        simp_all [step, sent]

theorem quietCopy {b v p : Mask I} (inc : Inside v p) (old : Inside p b)
    {t : Trial I} (clean : Inside (ideal b v t) v) : quiet b v p t := by
  induction t with
  | last a => exact silent inc old fun i h _ => clean i h
  | slot a next ih =>
    have slotOK := silent (a := a) inc old fun i h hb =>
      clean i (retain b (step b v a) (next (step b v a)) i h hb)
    rw [ideal, slotOK.1] at clean
    exact ⟨slotOK, ih v clean⟩

/-- One physical change, anywhere in the round. Prior trials produce
no new blocked admission on the old mask. The last physical report
decodes the trial on the new mask, even after further repetitions. -/
theorem oneChange {old v p : Mask I} (inc : Inside v p) (blocked : Inside p old)
    {t : Trial I} (clean : Inside (ideal old v t) v)
    (b : Mask I) (before after : Nat) :
    run b v (run old v p t before).2 t (after+1) =
      (ideal b v t, merge b p (ideal b v t)) := by
  have stable : (run old v p t before).2 = p := by
    cases before with
    | zero => rfl
    | succ n =>
      rw [repeatTrial (show Enough old v p from fun i h _ => inc i h)]
      change merge old p (ideal old v t) = p
      funext i
      have h := blocked i
      have l := inc i
      have g := clean i
      cases ep : p i <;> cases eo : old i <;> cases ev : v i <;>
        cases ew : ideal old v t i <;> simp_all [merge]
  rw [stable]
  exact repeatTrial (fun i h _ => inc i h) t after

/-- An excess resident at the end was already excess at entry, and
its exit remained blocked on the trial mask. -/
theorem excess {b v p : Mask I} {t : Trial I} {i : I}
    (real : merge b p (ideal b v t) i = true)
    (absent : ideal b v t i = false) :
    p i = true ∧ v i = false ∧ b i = true := by
  have h := retain b v t i
  cases eb : b i <;> cases ep : p i <;> cases ev : v i <;>
    simp_all [merge]

end Trial

/-- Bernoulli's inequality in integer units, allowing a zero horizon. -/
theorem stay {w r : Nat} (legal : r ≤ w) (n : Nat) :
    w^(n+1) ≤ w*(w-r)^n + n*r*w^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := Nat.mul_le_mul_right w ih
    have b := Nat.mul_le_mul_left (r*w) (Nat.pow_le_pow_left (Nat.sub_le w r) n)
    have h := congrArg (fun z => z*w*(w-r)^n) (Nat.add_sub_of_le legal)
    simp only [Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
      Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at a b h ⊢
    omega

/-- For n+1 physical epochs, p/w is the desired probability of one
uniform change, r/w the physical probability per epoch. The all-copy
mass covers 1−p/w, and p/w minus the mass of a unique change is at
most r/w + (p/w)^2. -/
theorem clock {w r p n : Nat} (legal : r ≤ w)
    (lo : (n+1)*r ≤ p) (hi : p ≤ (n+1)*r+r) :
    w^(n+2) ≤ w*(w-r)^(n+1) + p*w^(n+1) ∧
    p*w^(n+1) ≤ (n+1)*r*w*(w-r)^n + r*w^(n+1) + p*p*w^n := by
  constructor
  · exact Nat.le_trans (stay legal (n+1))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ lo) _)
  · have a := Nat.mul_le_mul_left ((n+1)*r) (stay legal n)
    have b := Nat.mul_le_mul_right (w^(n+1)) hi
    have e := Nat.mul_le_mul_right (w^n)
      (Nat.mul_le_mul lo (Nat.le_trans (Nat.mul_le_mul_right r (Nat.le_succ n)) lo))
    simp only [Nat.pow_succ, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at a b e ⊢
    omega

/-- Finite weighted ideal histories. The final three counters count
copy rounds with a new blocked admission, changes coinciding with the
same *hypothetical* event, and changes. A fork allows all other
randomness, including the new mask sampled before the independent
clock. The entry count is taken before the free queries. -/
inductive Rounds (d q : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | stop {n m} (cap : n ≤ d) : Rounds d q 0 n m 0 0 0
  | fork {e n m u a z f a' z' f'}
      (left : Rounds d q e n m a z f) (right : Rounds d q e n u a' z' f') :
      Rounds d q e n (m+u) (a+a') (z+z') (f+f')
  | flag {e n i j m u h a z f a' z' f'}
      (cap : n ≤ d) (event : h ≤ 1) (growth : n+h ≤ i)
      (split : m+u = q*u)
      (copy : Rounds d q e i m a z f) (fresh : Rounds d q e j u a' z' f') :
      Rounds d q (e+1) n (m+u) (m*h+a+a') (u*h+z+z') (u+f+f')

/-- Exact flag expectation, exact relation between copy and redraw
counts for a predictable event, and the resident charge. -/
theorem counts {d q e n m a z f : Nat} (tree : Rounds d q e n m a z f) :
    q*f = e*m ∧ a+z = q*z ∧ a+m*n ≤ d*(m+f) := by
  induction tree with
  | stop cap =>
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, true_and]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ cap
  | fork _ _ l r =>
    obtain ⟨la, lb, lc⟩ := l
    obtain ⟨ra, rb, rc⟩ := r
    simp only [Nat.add_mul, Nat.mul_add] at la lb lc ra rb rc ⊢
    omega
  | @flag e n i j m u h a z f a' z' f' cap _ growth split _ _ l r =>
    obtain ⟨la, lb, lc⟩ := l
    obtain ⟨ra, rb, rc⟩ := r
    have ratio := congrArg (fun w => w*h) split
    have inc := Nat.mul_le_mul_left m growth
    have drop := Nat.mul_le_mul_left u cap
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm] at la lb lc ra rb rc ratio inc drop split ⊢
    omega

/-- s = u/w is a lower bound on each label's probability of success.
An initial excess survives only if it survives every independent
chance of size s/q to be released. The last coordinate sums the
incoming masses over a finite horizon. -/
inductive Survival (q u w : Nat) : Nat → Nat → Nat → Nat → Prop
  | stop {m} : Survival q u w 0 m m 0
  | next {e m n z t} (decrease : u*m+q*w*n ≤ q*w*m)
      (tail : Survival q u w e n z t) :
      Survival q u w (e+1) m z (m+t)

/-- Geometric charge, retaining the nonnegative terminal mass. -/
theorem geometric {q u w e m z t : Nat} (rows : Survival q u w e m z t) :
    u*t+q*w*z ≤ q*w*m := by
  induction rows with
  | stop => simp
  | next h _ ih => rw [Nat.mul_add]; omega

def rounds (k : Nat) : Nat := k*k*k

/-- With p/w = 1/k², a mismatch mass c (out of w) after matching
all common clock paths costs at most 1/k + k³r/w over k³ rounds. -/
theorem clockScale {w r p n c k : Nat} (pos : 0 < w) (legal : r ≤ w)
    (lo : (n+1)*r ≤ p) (hi : p ≤ (n+1)*r+r) (grid : k*k*p = w)
    (coupled : c*w^n + (n+1)*r*(w-r)^n ≤ p*w^n) :
    k*(rounds k*c) ≤ w + k*(rounds k*r) := by
  have oneRound : w*c ≤ w*r + p*p := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < w^n from Nat.pow_pos pos)
    have a := (clock legal lo hi).2
    have b := Nat.mul_le_mul_left w coupled
    simp only [Nat.pow_succ, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm] at a b ⊢
    omega
  apply Nat.le_of_mul_le_mul_left _ pos
  have a := Nat.mul_le_mul_left (k*k*(k*k)) oneRound
  have b := congrArg (fun z => z*z) grid
  simp only [rounds, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at a b ⊢
  omega

/-- At N=k³ and p=1/k², the total mass of coincidences is at most
2d/k. The exceptional round fraction costs at most (1+d)/k. -/
theorem rare {k d n m a z f : Nat} (big : 2 ≤ k)
    (tree : Rounds d (k*k) (rounds k) n m a z f) :
    f = k*m ∧ k*z ≤ 2*d*m ∧ f+a ≤ k*k*((1+d)*m) := by
  obtain ⟨freq, split, charge⟩ := counts tree
  have km : 0 < k := by omega
  have eq : f = k*m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos km km)
    rw [freq, rounds, Nat.mul_assoc (k*k)]
  rw [eq] at charge
  have bound : (k-1)*z ≤ d*m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
    have h : (k+1)*((k-1)*z) = (k*k*z+k*z)-(k*z+z) := by
      rw [← Nat.mul_assoc, Nat.mul_sub, Nat.sub_mul, Nat.mul_one]
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
    rw [h]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm] at charge split ⊢
    omega
  refine ⟨eq, ?_, ?_⟩
  · have b := Nat.mul_le_mul_right z big
    rw [Nat.sub_mul, Nat.one_mul] at bound
    rw [Nat.mul_assoc 2]
    omega
  · have h := Nat.mul_le_mul_right k big
    have inc : k+1 ≤ k*k := by omega
    have a₁ := Nat.mul_le_mul_right m inc
    have a₂ := Nat.mul_le_mul_right (m*d) inc
    rw [eq]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm] at charge a₁ a₂ ⊢
    omega

/-- Bound a complete chunk's error per coordinate. All probabilities
and expectations have common mass m. The constants r and c represent
a physical flag and a clock mismatch on this grid, h bounds bad
chunks, t sums excess survival probabilities, and n counts physical
trials per round. The payment hypothesis charges bad chunks, exceptional
rounds, excess residents and unpriced epochs respectively. -/
theorem budget {k d n m a z f v u w last t r c h gap : Nat}
    (big : 2 ≤ k)
    (tree : Rounds d (k*k) (rounds k) v m a z f)
    (life : Survival (k*k) u w (rounds k) m last t)
    (timer : k*(rounds k*c) ≤ m+k*(rounds k*r))
    (bad : h ≤ rounds k*c+z+(rounds k+1)*d*r)
    (payment : rounds k*n*gap ≤
      d*(n*(rounds k*h+f+a+t)+(rounds k+1)*d*m)) :
    u*k*rounds k*n*gap ≤ d*(rounds k*n*(u*((2+3*d)*m+k*(rounds k*r+(rounds k+1)*d*r))+w*m)
      + u*k*(rounds k+1)*d*m) := by
  obtain ⟨_, coincidence, exceptional⟩ := rare big tree
  have risk : k*h ≤ (1+2*d)*m + k*(rounds k*r+(rounds k+1)*d*r) := by
    have weighted := Nat.mul_le_mul_left k bad
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at weighted ⊢
    omega
  let Y := (2+3*d)*m+k*(rounds k*r+(rounds k+1)*d*r)
  have ordinary : rounds k*h+f+a ≤ k*k*Y := by
    have weighted := Nat.mul_le_mul_left (k*k) risk
    have divide : Y = ((1+2*d)*m+k*(rounds k*r+(rounds k+1)*d*r)) + (1+d)*m := by
      unfold Y
      rw [show 2+3*d = (1+2*d)+(1+d) by omega, Nat.add_mul (1+2*d)]
      omega
    rw [divide, Nat.mul_add (k*k), rounds, Nat.mul_assoc (k*k) k, Nat.add_assoc _ f a]
    exact Nat.add_le_add weighted exceptional
  have all : u*(rounds k*h+f+a+t) ≤ k*k*(u*Y+w*m) := by
    have base := Nat.mul_le_mul_left u ordinary
    have extra := geometric life
    rw [Nat.mul_add u, Nat.mul_add (k*k), Nat.mul_left_comm (k*k) u, ← Nat.mul_assoc (k*k) w]
    omega
  have paid := Nat.mul_le_mul_left (u*k) payment
  have total := Nat.mul_le_mul_left (d*n*k) all
  change u*k*rounds k*n*gap ≤ d*(rounds k*n*(u*Y+w*m)+u*k*(rounds k+1)*d*m)
  simp only [rounds, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm] at paid total ⊢
  omega

end Routing.MultiBlock

import Std

/-!
# Finite prices with an unannounced common redraw

On a copy, either the epoch adds a mark or the entire list of slot
actions uses old labels. In the latter case a redraw must follow the
same schedule until a slot gives a different observation. Finish every
test in that slot before releasing the controller. After release it
can stop or query more bits in any order. The continuations at all
leaves can differ, even at identical observations.

All means use integer masses. The compulsory tree and the optional
continuation can have different depths on each branch.
-/

namespace Routing.MultiDrift

variable {S I A : Type}

/-- A finite prefix of required tests. -/
inductive Plan (I : Type) where
  | stop
  | ask (i : I) (live dead : Plan I)

namespace Plan

/-- A slot's list contains first occurrences since the beginning of this
epoch. The next slot is obligatory only if all answers still agree. -/
def slot (old : I → Bool) : List I → Plan I → Plan I
  | [], p => p
  | i :: is, p =>
    .ask i (slot old is (if old i then p else .stop))
           (slot old is (if old i then .stop else p))

def schedule (old : I → Bool) : List (List I) → Plan I
  | [] => .stop
  | is :: rest => slot old is (schedule old rest)

/-- Reading exactly the indicated labels leaves the indicated subtree. -/
inductive Reads (now : I → Bool) : Plan I → List I → Plan I → Prop
  | nil {p} : Reads now p [] p
  | cons {i p q is t} (more : Reads now (if now i then p else q) is t) :
      Reads now (.ask i p q) (i :: is) t

/-- Even a mismatch on the first test enforces the rest of this slot. -/
theorem simultaneous (old now : I → Bool) (is : List I) (rest : List (List I)) :
    Reads now (schedule old (is :: rest)) is
      (if is.all (fun i => now i == old i) then schedule old rest else .stop) := by
  suffices ∀ p, Reads now (slot old is p) is
      (if is.all (fun i => now i == old i) then p else .stop) from this _
  induction is with
  | nil => intro p; exact .nil
  | cons i is ih =>
    intro p
    rw [slot]
    apply Reads.cons
    cases h : now i <;> cases e : old i <;>
      simp [List.all, h, e] <;> first | simpa using ih p | simpa using ih .stop


/-- Padding by unused fair bits permits exact evaluation with additions. -/
def weight (hit miss : S → I → S) (V : S → Int) (s : S) : Nat → Plan I → Int
  | n, .stop => (2 : Int)^n * V s
  | 0, .ask _ _ _ => 0
  | n+1, .ask i l r => weight hit miss V (hit s i) n l + weight hit miss V (miss s i) n r

private def Fits : Nat → Plan I → Prop
  | _, .stop => True
  | 0, .ask _ _ _ => False
  | n+1, .ask _ l r => Fits n l ∧ Fits n r

private theorem slotFits (old : I → Bool) (is : List I) {n : Nat} {p : Plan I}
    (ok : Fits n p) : Fits (is.length+n) (slot old is p) := by
  induction is generalizing p with
  | nil => simpa [slot] using ok
  | cons i is ih =>
    rw [List.length_cons, Nat.succ_add, slot, Fits]
    have leaf := ih (p := .stop) (by simp [Fits])
    cases old i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨leaf, ih ok⟩
    · exact ⟨ih ok, leaf⟩

private theorem scheduleFits (old : I → Bool) (lists : List (List I)) {n : Nat}
    (len : lists.flatten.length ≤ n) : Fits n (schedule old lists) := by
  induction lists generalizing n with
  | nil => simp [schedule, Fits]
  | cons is rest ih =>
    rw [List.flatten_cons, List.length_append] at len
    rw [schedule, ← Nat.add_sub_of_le (show is.length ≤ n by omega)]
    exact slotFits old is (ih (by omega))

end Plan

/-- A schedule specifies only the new labels in each batch of tests
on a redraw. The copy reward includes all slots, including repetitions.
B bounds the reward of an epoch on a redraw or a copy adding marks. -/
structure Model (S I A : Type) where
  d : Nat
  P : Nat
  Q : Nat
  U : Nat
  D : Nat
  redraw : 0 < Q
  bits : 0 < U + D
  B : Nat
  start : S
  known : S → Nat
  untested : S → I → Prop
  hit : S → I → S
  miss : S → I → S
  capacity : ∀ s, known s ≤ d
  advance : ∀ s i, untested s i →
    known s < known (hit s i) ∧ known s < known (miss s i)
  old : S → I → Bool
  legal : S → A → Prop
  batches : S → A → List (List I)
  reward : S → A → Int

def Model.plan (G : Model S I A) (s : S) (a : A) : Plan I :=
  Plan.schedule (G.old s) (G.batches s a)

variable {G : Model S I A}

/-- Exact conditional means on the compulsory part. Multiply through by
a common denominator of all the means for a rational instance. -/
inductive Mean (G : Model S I A) (V : S → Int) : S → Plan I → Int → Prop
  | stop {s} : Mean G V s .stop (V s)
  | ask {s i l r a b w} (live : Mean G V (G.hit s i) l a)
      (dead : Mean G V (G.miss s i) r b)
      (eq : ((G.U : Int) + G.D) * w = G.U*a + G.D*b) :
      Mean G V s (.ask i l r) w


private theorem fairTree {s : S} {V : S → Int} {n : Nat} {p : Plan I}
    (u : G.U = 1) (d : G.D = 1) (ok : Plan.Fits n p) (k : Int) :
    Mean G (fun z => k * (2 : Int)^n * V z) s p (k * Plan.weight G.hit G.miss V s n p) := by
  induction p generalizing s n k with
  | stop =>
    rw [Plan.weight, ← Int.mul_assoc]
    exact .stop
  | ask i l r hl hr =>
    cases n with
    | zero => exact False.elim ok
    | succ n =>
      rw [Plan.Fits] at ok
      rw [Plan.weight, Int.pow_succ, Int.mul_comm ((2 : Int)^n), ← Int.mul_assoc k]
      apply Mean.ask (hl ok.1 (k*2)) (hr ok.2 (k*2))
      rw [u, d, Int.natCast_one, Int.one_mul, Int.one_mul, show (1:Int)+1=2 by rfl,
        ← Int.mul_assoc, Int.mul_comm (2:Int) k, Int.mul_add]

/-- An executable certificate for fair exits. No branch can exhaust
the supply of bits when every listed test fits in the budget. -/
theorem Mean.fair {s : S} {V : S → Int} {n : Nat} {old : I → Bool} {lists : List (List I)}
    (u : G.U = 1) (d : G.D = 1) (len : lists.flatten.length ≤ n) :
    Mean G (fun z => (2 : Int)^n * V z) s (Plan.schedule old lists)
      (Plan.weight G.hit G.miss V s n (Plan.schedule old lists)) := by
  simpa only [Int.one_mul] using
    fairTree (s := s) (V := V) u d (Plan.scheduleFits old lists len) 1

/-- The two local checks price a new label and a schedule on old labels. -/
structure Certificate (G : Model S I A) where
  g : Int
  M : Nat
  V : S → Int
  W : S → A → Int
  bounded : ∀ s, -(M : Int) ≤ V s ∧ V s ≤ M
  probe : ∀ s i, G.untested s i →
    G.U * V (G.hit s i) + G.D * V (G.miss s i) ≤ ((G.U : Int)+G.D)*V s
  mean : ∀ s a, G.legal s a → Mean G V G.start (G.plan s a) (W s a)
  settled : ∀ s a, G.legal s a → G.reward s a + W s a ≤ g + V s

abbrev Outcome (S : Type) := S → Nat → Int → Prop

/-- Once the required prefix has run, any adaptive sequence of legal
fresh tests can be used, or the history may go straight to a leaf. -/
inductive Tree (G : Model S I A) (tail : Outcome S) : S → Plan I → Nat → Int → Prop
  | done {s m w} (leaf : tail s m w) : Tree G tail s .stop m w
  | extra {s i u v x y} (ok : G.untested s i)
      (live : Tree G tail (G.hit s i) .stop u x)
      (dead : Tree G tail (G.miss s i) .stop v y)
      (mass : G.D*u = G.U*v) : Tree G tail s .stop (u+v) (x+y)
  | ask {s i p q u v x y} (ok : G.untested s i)
      (live : Tree G tail (G.hit s i) p u x)
      (dead : Tree G tail (G.miss s i) q v y)
      (mass : G.D*u = G.U*v) : Tree G tail s (.ask i p q) (u+v) (x+y)

/-- Upper version of the integer-mass averaging lemma. -/
theorem combine {P Q u v : Nat} {a b c x y scale : Int}
    (pos : 0 < P+Q) (mass : Q*u = P*v)
    (left : scale*x ≤ u*a) (right : scale*y ≤ v*b)
    (price : P*a+Q*b ≤ ((P : Int)+Q)*c) :
    scale*(x+y) ≤ ((u+v : Nat) : Int)*c := by
  have den : 0 < (P : Int)+Q := by omega
  have split : (Q : Int)*u = (P : Int)*v := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, mass]
  have duplicate : ((u : Int)+v)*(P*a+Q*b) = ((P : Int)+Q)*(u*a+v*b) := by
    have ha := congrArg (fun z => z*a) split
    have hb := congrArg (fun z => z*b) split
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      at ha hb ⊢
    omega
  have h := Int.mul_le_mul_of_nonneg_left price (Int.ofNat_nonneg (u+v))
  rw [Int.natCast_add, duplicate, Int.mul_left_comm _ _ c] at h
  apply Int.le_of_mul_le_mul_left _ den
  rw [Int.natCast_add, Int.mul_add scale]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.add_le_add left right) (by omega)) h

/-- A compulsory test guarantees strict growth on every leaf. -/
def Advance (G : Model S I A) (s : S) (p : Plan I) (z : S) : Prop :=
  (s = z ∧ p = .stop) ∨ G.known s < G.known z

private theorem extend {s t z : S} {p q : Plan I} (h : G.known s < G.known t)
    (e : Advance G t q z) : Advance G s p z := by
  right
  rcases e with ⟨rfl, _⟩ | h'
  · exact h
  · exact Nat.lt_trans h h'

private theorem mix {a b w R K : Int} (pos : 0 ≤ K)
    (h : G.U*a + G.D*b ≤ ((G.U : Int)+G.D)*w) :
    G.U*(R+K*a) + G.D*(R+K*b) ≤ ((G.U : Int)+G.D)*(R+K*w) := by
  have l := Int.mul_le_mul_of_nonneg_left h pos
  simp only [Int.mul_add, Int.add_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at l ⊢
  omega

namespace Certificate

variable (c : Certificate G)

/-- Conditional averages inherit the pointwise ceiling. -/
theorem ceiling {s : S} {p : Plan I} {w : Int} (ev : Mean G c.V s p w) : w ≤ c.M := by
  induction ev with
  | stop => exact (c.bounded _).2
  | ask _ _ eq l r =>
    apply Int.le_of_mul_le_mul_left _ (show 0 < (G.U : Int)+G.D by have := G.bits; omega)
    rw [eq, Int.add_mul]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left l (Int.ofNat_nonneg G.U))
      (Int.mul_le_mul_of_nonneg_left r (Int.ofNat_nonneg G.D))

/-- Integrate the forced prefix exactly and optional probes by inequality.
The leaf score can include every future action. -/
theorem probes {tail : Outcome S} {s : S} {p : Plan I} {m : Nat} {w a : Int}
    (tree : Tree G tail s p m w) (ev : Mean G c.V s p a)
    {R K scale : Int} (pos : 0 ≤ K)
    (last : ∀ z n x, tail z n x → Advance G s p z → scale*x ≤ n*(R+K*c.V z)) :
    scale*w ≤ m*(R+K*a) := by
  induction tree generalizing a with
  | done h =>
    cases ev
    exact last _ _ _ h (Or.inl ⟨rfl, rfl⟩)
  | @extra s i u v x y ok _ _ mass l r =>
    cases ev
    obtain ⟨yes, no⟩ := G.advance s i ok
    exact combine G.bits mass
      (l .stop fun _ _ _ h e => last _ _ _ h (extend yes e))
      (r .stop fun _ _ _ h e => last _ _ _ h (extend no e))
      (mix pos (c.probe s i ok))
  | @ask s i p q u v x y ok _ _ mass l r =>
    cases ev with
    | ask live dead eq =>
      obtain ⟨yes, no⟩ := G.advance s i ok
      exact combine G.bits mass
        (l live fun _ _ _ h e => last _ _ _ h (extend yes e))
        (r dead fun _ _ _ h e => last _ _ _ h (extend no e))
        (mix (G := G) pos (by omega))

end Certificate

/-- Include the current epoch's realized reward in the leaf score. -/
def Model.pay (G : Model S I A) (tail : Outcome S) : Outcome S :=
  fun z n w => ∃ f x, f ≤ (G.B : Int) ∧ tail z n x ∧ w = n*f+x

/-- A settled copy preserves the state and earns the schedule reward.
The accompanying redraw must execute its prefix. For a copy adding
a mark we expose the first new query and relax the entire redraw. -/
inductive Epoch (G : Model S I A) (tail : Outcome S) : Outcome S
  | settled {s a u v x y} (ready : G.legal s a) (copy : tail s u x)
      (fresh : Tree G (G.pay tail) G.start (G.plan s a) v y)
      (mass : G.Q*u = G.P*v) :
      Epoch G tail s (u+v) (u*G.reward s a+x+y)
  | tries {s i l k v x z y} (ok : G.untested s i)
      (live : Tree G (G.pay tail) (G.hit s i) .stop l x)
      (dead : Tree G (G.pay tail) (G.miss s i) .stop k z)
      (fresh : Tree G (G.pay tail) G.start .stop v y)
      (bits : G.D*l = G.U*k) (mass : G.Q*(l+k) = G.P*v) :
      Epoch G tail s (l+k+v) (x+z+y)

def history (G : Model S I A) : Nat → Outcome S
  | 0 => fun _ _ w => w = 0
  | e+1 => Epoch G (history G e)

def Model.den (G : Model S I A) : Int := (G.P : Int) + G.Q
def Model.scale (G : Model S I A) : Int := G.den * G.Q
def Model.sq (G : Model S I A) : Int := G.den * G.den

private theorem positive (G : Model S I A) : 0 ≤ G.scale ∧ 0 ≤ G.sq := by
  have h : 0 ≤ G.den := by unfold Model.den; omega
  exact ⟨Int.mul_nonneg h (Int.ofNat_nonneg G.Q), Int.mul_nonneg h h⟩

namespace Certificate

variable (c : Certificate G)

/-- A single extra mark pays for an exceptional copy. -/
def C : Int := G.B + c.g.natAbs + 2*(c.M : Int)
def reserve (s : S) : Int := c.C * G.known s
def penalty : Int := c.C * (G.d+1 : Int)
def need (s : S) (W : Int) : Int := c.g + c.V s - W - c.reserve s

/-- These are the corrected potential V/r − C·known and the adjusted
price g + r·C·(d+1), both multiplied by the same positive scale. -/
def phi (s : S) : Int := G.sq*c.V s - G.scale*c.reserve s
def goal : Int := G.scale*c.g + (G.Q : Int)*G.Q*c.penalty
def cap : Int := G.sq*c.M + G.scale*c.C*G.d

def bound (tail : Outcome S) (H : Int) : Prop :=
  ∀ s m w, tail s m w → G.scale*w ≤ m*(H+c.phi s)

private theorem nonneg : 0 ≤ c.C := by unfold C; omega

private theorem charge {s : S} {W : Int} (hw : W ≤ c.M) :
    (G.B : Int) ≤ c.g + c.V s - W + c.C := by
  have h := (c.bounded s).1
  have h' := Int.le_natAbs (a := -c.g)
  rw [Int.natAbs_neg] at h'
  unfold C
  omega

/-- On a copy that discovers a bit the number of marks increases. -/
theorem discovery {s z : S} (grow : G.known s < G.known z) :
    (G.B : Int) ≤ c.need s (c.V G.start) + c.reserve z := by
  have a := Int.mul_le_mul_of_nonneg_left
    (show (G.known s : Int)+1 ≤ G.known z by omega) c.nonneg
  rw [Int.mul_add, Int.mul_one] at a
  have b := c.charge (s := s) (c.bounded G.start).2
  unfold need reserve
  omega

/-- A redraw can erase at most d marks. -/
theorem reset {s : S} {W : Int} (z : S) (hw : W ≤ c.M) :
    (G.B : Int) ≤ c.need s W + c.penalty + c.reserve z := by
  have a := Int.mul_le_mul_of_nonneg_left
    (show (G.known s : Int) ≤ G.d by have := G.capacity s; omega) c.nonneg
  have b := c.charge (s := s) hw
  have u := Int.mul_nonneg c.nonneg (Int.ofNat_nonneg (G.known z))
  unfold need penalty reserve
  rw [Int.mul_add, Int.mul_one]
  omega

private theorem book {tail : Outcome S} {H R : Int} (h : c.bound tail H)
    {z : S} {n : Nat} {x f : Int} (run : tail z n x) (price : f ≤ R + c.reserve z) :
    G.scale*(n*f+x) ≤ n*(H+G.scale*R+G.sq*c.V z) := by
  have a := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left price (positive G).1)
    (Int.ofNat_nonneg n)
  have b := h z n x run
  unfold phi at b
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_left_comm, Int.mul_comm, Int.mul_assoc] at a b ⊢
  omega

private theorem integrate {tail : Outcome S} {H R : Int} (h : c.bound tail H)
    {s : S} {p : Plan I} {m : Nat} {w W : Int} (tree : Tree G (G.pay tail) s p m w)
    (ev : Mean G c.V s p W)
    (price : ∀ z, Advance G s p z → (G.B : Int) ≤ R + c.reserve z) :
    G.scale*w ≤ m*(H+G.scale*R+G.sq*W) := by
  apply c.probes tree ev (positive G).2
  rintro z n _ ⟨f, x, hi, run, rfl⟩ e
  exact c.book h run (Int.le_trans hi (price z e))

/-- On the redraw side the first disagreement releases exactly the
remaining slots. Their continuation is bounded by the optional tests. -/
theorem redraw {tail : Outcome S} {H : Int} (h : c.bound tail H)
    (s : S) {p : Plan I} {m : Nat} {w W : Int}
    (tree : Tree G (G.pay tail) G.start p m w) (ev : Mean G c.V G.start p W) :
    G.scale*w ≤ m*(H+G.scale*(c.need s W+c.penalty)+G.sq*W) :=
  c.integrate h tree ev fun z _ => c.reset z (c.ceiling ev)

private theorem opened {tail : Outcome S} {H : Int} (h : c.bound tail H)
    {s t : S} (grow : G.known s < G.known t)
    {n : Nat} {w : Int} (tree : Tree G (G.pay tail) t .stop n w) :
    G.scale*w ≤ n*(H+G.scale*c.need s (c.V G.start)+G.sq*c.V t) := by
  apply c.integrate h tree .stop
  intro z e
  apply c.discovery
  rcases e with ⟨rfl, _⟩ | h'
  · exact grow
  · exact Nat.lt_trans grow h'

/-- The compulsory mean W cancels across the unannounced flag. -/
theorem flag {s : S} {H W x y : Int} {u v : Nat} (mass : G.Q*u = G.P*v)
    (copy : G.scale*x ≤ u*(H+G.scale*c.need s W+G.sq*c.V s))
    (fresh : G.scale*y ≤ v*(H+G.scale*(c.need s W+c.penalty)+G.sq*W)) :
    G.scale*(x+y) ≤ ((u+v : Nat) : Int)*(H+c.goal+c.phi s) := by
  apply combine (by have := G.redraw; omega) mass copy fresh
  simp only [goal, phi, need, Model.scale, Model.sq, Model.den, Int.mul_add, Int.add_mul,
    Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-- The first new test can occur in any slot. In its absence the full
settled inequality applies, including every later compulsory batch. -/
theorem drift {tail : Outcome S} {H : Int} (h : c.bound tail H) :
    c.bound (Epoch G tail) (H+c.goal) := by
  intro s m w tree
  cases tree with
  | @settled s a u v x y legal copy fresh mass =>
    apply c.flag mass _ (c.redraw h s fresh (c.mean s a legal))
    apply c.book h copy
    have := c.settled s a legal
    unfold need
    omega
  | @tries s i l k v x z y ok live dead fresh bits mass =>
    obtain ⟨yes, no⟩ := G.advance s i ok
    apply c.flag mass _ (c.redraw h s fresh .stop)
    exact combine G.bits bits (c.opened h yes live) (c.opened h no dead)
      (mix (positive G).2 (c.probe s i ok))

/-- Both endpoint contributions are uniform in the horizon. -/
theorem range (s : S) : -c.cap ≤ c.phi s ∧ c.phi s ≤ G.sq*c.M := by
  obtain ⟨a, b⟩ := positive G
  obtain ⟨lo, hi⟩ := c.bounded s
  have x := Int.mul_le_mul_of_nonneg_left lo b
  have y := Int.mul_le_mul_of_nonneg_left hi b
  have z := Int.mul_nonneg a c.nonneg
  have j := Int.mul_nonneg z (Int.ofNat_nonneg (G.known s))
  have u := Int.mul_le_mul_of_nonneg_left
    (show (G.known s : Int) ≤ G.d by have := G.capacity s; omega) z
  rw [Int.mul_neg] at x
  unfold phi reserve cap
  rw [← Int.mul_assoc G.scale]
  omega

/-- Telescoping with the actual initial potential. -/
theorem horizon (E : Nat) : c.bound (history G E) (E*c.goal+c.cap) := by
  induction E with
  | zero =>
    intro s m w run
    have eq : w = 0 := run
    rw [eq, Int.mul_zero, Int.natCast_zero, Int.zero_mul]
    have := (c.range s).1
    exact Int.mul_nonneg (Int.ofNat_nonneg m) (by omega)
  | succ E ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul,
      show (E : Int)*c.goal+c.goal+c.cap = (E : Int)*c.goal+c.cap+c.goal by omega]
    exact c.drift ih

/-- At positive mass, divide by m·den·Q for the expected total reward
upper bound E·g + E·r·C·(d+1) + 2M/r + C·d. -/
theorem finite {E m : Nat} {s : S} {w : Int} (tree : history G E s m w) :
    G.scale*w ≤ m*(E*(G.scale*c.g + (G.Q : Int)*G.Q*c.C*(G.d+1 : Int)) +
      (2*G.sq*c.M + G.scale*c.C*G.d)) := by
  apply Int.le_trans (c.horizon E s m w tree)
  apply Int.mul_le_mul_of_nonneg_left _ (Int.ofNat_nonneg m)
  have := (c.range s).2
  unfold goal penalty cap
  rw [← Int.mul_assoc ((G.Q : Int)*G.Q) c.C, Int.mul_assoc 2]
  omega

end Certificate
end Routing.MultiDrift

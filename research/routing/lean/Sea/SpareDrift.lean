import Std

/-!
# A finite lower bound for matching queues with hidden redraws

Use signed integer prices per epoch. The first action is chosen before
the flag. Conditional on a copy only new admissions to untested labels
reveal bits. A redraw retests the entire first set from the empty state.
The history can branch separately on every observation and can see the
flag after the first slot. No stationarity or fixed stopping time is used.
-/

namespace Routing.SpareDrift

variable {S I A : Type}

/-- S records the marked exits, I indexes labels, A ranges over actions.
The two lists are the new probes on a copy and all probes on a redraw.
Old residents retry without consuming matching capacity. -/
structure Model (S I A : Type) where
  d : Nat
  k : Nat
  P : Nat
  Q : Nat
  U : Nat
  D : Nat
  redraw : 0 < Q
  bits : 0 < U + D
  start : S
  known : S → Nat
  failed : S → Nat
  rank : S → Nat
  free : S → I → Prop
  hit : S → I → S
  miss : S → I → S
  advance : ∀ s i, free s i →
    known s < known (hit s i) ∧ known s < known (miss s i)
  capacity : ∀ s, known s ≤ d ∧ failed s ≤ d ∧ rank s ≤ d
  legal : S → A → Prop
  sent : S → A → Nat
  rejected : S → A → Nat
  extra : S → A → List I
  fresh : S → A → List I
  limits : ∀ s a, legal s a →
    sent s a ≤ d ∧ (extra s a = [] → sent s a ≤ rank s)

variable {G : Model S I A}

/-- A certificate in integer units. The epoch length is k+1. F prices
failed exits and rejections, L rewards admissions. `pre` is a lower
bound for the potential after a specified list of fresh probes. -/
structure Certificate (G : Model S I A) where
  F : Nat
  L : Nat
  H : Int
  M : Nat
  V : S → Int
  pre : S → List I → Int
  bounded : ∀ s, -(M : Int) ≤ V s ∧ V s ≤ M
  base : ∀ s, pre s [] = V s
  probe : ∀ s i, G.free s i →
    ((G.U : Int) + G.D) * V s ≤ G.U * V (G.hit s i) + G.D * V (G.miss s i)
  first : ∀ s i t, G.free s i →
    ((G.U : Int) + G.D) * pre s (i::t) ≤
      G.U * pre (G.hit s i) t + G.D * pre (G.miss s i) t
  lower : ∀ s a, G.legal s a → -(M : Int) ≤ pre G.start (G.fresh s a)
  settled : ∀ s a, G.legal s a → G.extra s a = [] →
    H + V s ≤ (F : Int) * (G.k + 1 : Int) * G.failed s -
      (L : Int) * (G.sent s a + (G.k : Int) * G.rank s) + pre G.start (G.fresh s a)

abbrev Outcome (S : Type) := S → Nat → Int → Prop

/-- Integer leaf masses. At each internal node the live and blocked
subtrees have mass ratio U:D, even when their later actions differ. -/
inductive Batch (G : Model S I A) (endAt : Outcome S) : S → List I → Nat → Int → Prop
  | done {s m w} (leaf : endAt s m w) : Batch G endAt s [] m w
  | step {s i t u v x y} (ok : G.free s i)
      (live : Batch G endAt (G.hit s i) t u x)
      (dead : Batch G endAt (G.miss s i) t v y)
      (mass : G.D * u = G.U * v) : Batch G endAt s (i::t) (u+v) (x+y)

/-- Average a lower bound over any two subtrees having the given split.
Neither the common normalization nor the numbers of leaves need agree. -/
theorem blend {P Q u v : Nat} {a b c x y scale : Int}
    (pos : 0 < P+Q) (mass : Q*u = P*v)
    (left : u*a ≤ scale*x) (right : v*b ≤ scale*y)
    (localBound : ((P : Int)+Q)*c ≤ P*a+Q*b) :
    ((u+v : Nat) : Int)*c ≤ scale*(x+y) := by
  have den : 0 < (P : Int)+Q := by omega
  have split : (Q : Int)*u = (P : Int)*v := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, mass]
  have eq : ((u : Int)+v)*(P*a+Q*b) = ((P : Int)+Q)*(u*a+v*b) := by
    rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, Int.add_mul, Int.add_mul (u : Int) (v : Int) (Q : Int),
      Int.mul_comm (u : Int) (P : Int), Int.mul_comm (v : Int) (P : Int),
      Int.mul_comm (u : Int) (Q : Int), Int.mul_comm (v : Int) (Q : Int), ← split]
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.add_comm, Int.add_left_comm,
      Int.add_assoc]
    rw [← Int.mul_assoc (Q : Int) (u : Int) b, split, Int.mul_assoc]
  have h := Int.mul_le_mul_of_nonneg_left localBound (Int.ofNat_nonneg (u+v))
  rw [Int.natCast_add, eq, Int.mul_left_comm] at h
  apply Int.le_of_mul_le_mul_left _ den
  rw [Int.natCast_add, Int.mul_add scale]
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left (Int.add_le_add left right) (by omega))

/-- A settled copy has no new probes. Every other copy strictly
increases the mark count, regardless of the observations. -/
def Advance (G : Model S I A) (s : S) (t : List I) (z : S) : Prop :=
  (s = z ∧ t = []) ∨ G.known s < G.known z

/-- Sum a local one-bit inequality along an arbitrary batch. The leaf
term can carry the rest of the epoch and every later epoch. -/
theorem probes {endAt : Outcome S} {s : S} {t : List I} {m : Nat} {w : Int}
    (tree : Batch G endAt s t m w) (pre : S → List I → Int)
    (step : ∀ z i js, G.free z i →
      ((G.U : Int)+G.D)*pre z (i::js) ≤
        G.U*pre (G.hit z i) js + G.D*pre (G.miss z i) js)
    {R scale B : Int} (pos : 0 ≤ B)
    (last : ∀ z n x, endAt z n x → Advance G s t z →
      n * (R + B*pre z []) ≤ scale*x) :
    m * (R + B*pre s t) ≤ scale*w := by
  induction tree with
  | done h => exact last _ _ _ h (Or.inl ⟨rfl, rfl⟩)
  | @step s i t u v x y ok _ _ mass ih₁ ih₂ =>
    have extend {a z : S} (h : G.known s < G.known a)
        (e : Advance G a t z) : Advance G s (i::t) z := by
      right
      rcases e with ⟨rfl, _⟩ | h'
      · exact h
      · exact Nat.lt_trans h h'
    obtain ⟨yes, no⟩ := G.advance s i ok
    apply blend G.bits mass
      (ih₁ fun z n c h e => last z n c h (extend yes e))
      (ih₂ fun z n c h e => last z n c h (extend no e))
    have h := Int.mul_le_mul_of_nonneg_left (step s i t ok) pos
    simp only [Int.mul_add, Int.add_mul, Int.mul_left_comm, Int.mul_comm,
      Int.mul_assoc] at h ⊢
    omega

def Model.den (G : Model S I A) : Int := (G.P : Int) + G.Q
def Model.scale (G : Model S I A) : Int := G.den * G.Q

namespace Certificate
variable (c : Certificate G)

/-- Per-slot score, including every retry and every rejection. The
failed marks *after* the tests are precisely the unsuccessful exits. -/
def score (s : S) (a : A) (z : S) : Int :=
  (c.F : Int) * ((G.failed z : Int) + G.rejected s a) - (c.L : Int) * G.sent s a

def afterSlot (tail : Outcome S) (s : S) (a : A) : Outcome S :=
  fun z n w => ∃ x, tail z n x ∧ w = n * c.score s a z + x

/-- Any legal causal continuation in the same epoch, including
empty and partial matchings at every decision. -/
def slots (tail : Outcome S) : Nat → Outcome S
  | 0 => tail
  | k+1 => fun s m w => ∃ a, G.legal s a ∧
      Batch G (c.afterSlot (slots tail k) s a) s (G.extra s a) m w

/-- A single choice precedes both branches. The continuations need not
agree across the two flags, even for indistinguishable queue reports. -/
def epoch (tail : Outcome S) : Outcome S :=
  fun s m w => ∃ a u v x y, G.legal s a ∧
    Batch G (c.afterSlot (c.slots tail G.k) s a) s (G.extra s a) u x ∧
    Batch G (c.afterSlot (c.slots tail G.k) s a) G.start (G.fresh s a) v y ∧
    G.Q*u = G.P*v ∧ m = u+v ∧ w = x+y

/-- The mass m and total weighted score w of an E-epoch decision tree.
Taking arbitrary leaf masses accommodates different depths. A zero-epoch
tree earns zero. The empty initial state makes its first flag immaterial. -/
def history : Nat → Outcome S
  | 0 => fun _ _ w => w = 0
  | e+1 => c.epoch (history e)

/-- C covers both the score of an exceptional epoch and the loss
relative to the proposed settled bound. -/
def C : Int :=
  c.H.natAbs + 2*(c.M : Int) + (G.k+1 : Int)*((c.F : Int)*G.d + (c.L : Int)*G.d)

def reserve (s : S) : Int := c.C * G.known s

def rate (s : S) : Int := (c.F : Int) * G.failed s - (c.L : Int) * G.rank s

def W (s : S) (a : A) : Int := c.pre G.start (G.fresh s a)

def need (s : S) (a : A) : Int := c.H + c.V s - c.W s a + c.reserve s

def penalty : Int := c.C * (G.d + 1 : Int)

/-- Multiply the corrected potential by the denominator once more to
keep the expected redraw charge integral. -/
def phi (s : S) : Int := G.den * G.den * c.V s + G.scale * c.reserve s

def goal : Int := G.scale * c.H - (G.Q : Int) * G.Q * c.penalty

def cap : Int := G.den * G.den * c.M + G.scale * c.C * G.d

/-- A continuation bound with arbitrary constant R, often already
accounting for earlier or later epochs. -/
def bound (tail : Outcome S) (R : Int) : Prop :=
  ∀ s m w, tail s m w → m * (R + c.phi s) ≤ G.scale*w

private theorem nonneg : 0 ≤ c.C := by
  have a := Int.mul_nonneg (Int.ofNat_nonneg c.F) (Int.ofNat_nonneg G.d)
  have b := Int.mul_nonneg (Int.ofNat_nonneg c.L) (Int.ofNat_nonneg G.d)
  have h : 0 ≤ (G.k+1 : Int)*((c.F : Int)*G.d + (c.L : Int)*G.d) :=
    Int.mul_nonneg (by omega) (by omega)
  unfold C
  omega

private theorem more {s z : S} (h : G.known s < G.known z) :
    c.reserve s + c.C ≤ c.reserve z := by
  have x := Int.mul_le_mul_of_nonneg_left (show ((G.known s : Int)+1) ≤ G.known z by omega)
    c.nonneg
  simpa only [reserve, Int.mul_add, Int.mul_one] using x

private theorem floor (s : S) (a : A) (z : S) (legal : G.legal s a) :
    -((c.L : Int)*G.d) ≤ c.score s a z := by
  have h := Int.mul_le_mul_of_nonneg_left
    (show (G.sent s a : Int) ≤ G.d by have := (G.limits s a legal).1; omega)
    (Int.ofNat_nonneg c.L)
  have x := Int.mul_nonneg (Int.ofNat_nonneg c.F)
    (show 0 ≤ ((G.failed z : Int) + G.rejected s a) by omega)
  unfold score
  omega

private theorem envelope (s : S) :
    -((c.L : Int)*G.d) ≤ c.rate s ∧ c.rate s ≤ (c.F : Int)*G.d := by
  obtain ⟨_, r, t⟩ := G.capacity s
  have h := Int.mul_le_mul_of_nonneg_left (show (G.rank s : Int) ≤ G.d by omega)
    (Int.ofNat_nonneg c.L)
  have x := Int.mul_le_mul_of_nonneg_left (show (G.failed s : Int) ≤ G.d by omega)
    (Int.ofNat_nonneg c.F)
  have j := Int.mul_nonneg (Int.ofNat_nonneg c.F) (Int.ofNat_nonneg (G.failed s))
  have l := Int.mul_nonneg (Int.ofNat_nonneg c.L) (Int.ofNat_nonneg (G.rank s))
  unfold rate
  omega

/-- Every later slot pays its old settled rate. If it opens a new
label, a single new mark also covers any loss in all remaining slots. -/
theorem later {s z : S} {a : A} {k : Nat} (legal : G.legal s a)
    (len : k ≤ G.k) (h : Advance G s (G.extra s a) z) :
    (k + 1 : Int) * c.rate s + c.reserve s ≤
      c.score s a z + (k : Int) * c.rate z + c.reserve z := by
  rcases h with ⟨rfl, none⟩ | grow
  · have x := (G.limits s a legal).2 none
    have p := Int.mul_le_mul_of_nonneg_left
      (show (G.sent s a : Int) ≤ G.rank s by omega) (Int.ofNat_nonneg c.L)
    have q := Int.mul_nonneg (Int.ofNat_nonneg c.F) (Int.ofNat_nonneg (G.rejected s a))
    simp only [rate, score, Int.add_mul, Int.mul_add, Int.one_mul]
    omega
  · have cost := c.floor s a z legal
    have v := Int.mul_le_mul_of_nonneg_left (c.envelope s).2
      (show 0 ≤ (k+1 : Int) by omega)
    have w := Int.mul_le_mul_of_nonneg_left (c.envelope z).1 (Int.ofNat_nonneg k)
    have p := Int.mul_nonneg (Int.ofNat_nonneg c.F) (Int.ofNat_nonneg G.d)
    have q := Int.mul_nonneg (Int.ofNat_nonneg c.L) (Int.ofNat_nonneg G.d)
    have u := Int.mul_le_mul_of_nonneg_right
      (show (k+1 : Int) ≤ (G.k+1 : Int) by omega)
      (show 0 ≤ (c.F : Int)*G.d + (c.L : Int)*G.d by omega)
    have r := c.more grow
    unfold C at r
    simp only [Int.mul_neg, Int.mul_add, Int.add_mul, Int.one_mul] at r u v w ⊢
    omega

private theorem exceptional {s : S} {a : A} (z : S) (legal : G.legal s a) :
    c.H + c.V s - c.W s a ≤ c.score s a z + (G.k : Int) * c.rate z + c.C := by
  have h := (c.bounded s).2
  have l : -(c.M : Int) ≤ c.W s a := c.lower s a legal
  have cost := c.floor s a z legal
  have w := Int.mul_le_mul_of_nonneg_left (c.envelope z).1 (Int.ofNat_nonneg G.k)
  have p := Int.mul_nonneg (Int.ofNat_nonneg c.F) (Int.ofNat_nonneg G.d)
  have n := Int.mul_nonneg (Int.ofNat_nonneg G.k) p
  have r := Int.le_natAbs (a := c.H)
  unfold C
  simp only [Int.mul_neg, Int.mul_add, Int.add_mul, Int.one_mul] at w ⊢
  omega

/-- The settled test is required only for first actions with no new
probe on a copy. Thus its tested live subset can be empty or partial. -/
theorem opening {s z : S} {a : A} (legal : G.legal s a)
    (e : Advance G s (G.extra s a) z) :
    c.need s a ≤ c.score s a z + (G.k : Int) * c.rate z + c.reserve z := by
  unfold need
  rcases e with ⟨rfl, none⟩ | grow
  · have h := c.settled s a legal none
    have j := Int.mul_nonneg (Int.ofNat_nonneg c.F) (Int.ofNat_nonneg (G.rejected s a))
    simp only [W, score, rate, Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul,
      Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at h j ⊢
    omega
  · have h := c.exceptional z legal
    have u := c.more grow
    omega

/-- One redraw can erase at most d old marks. Its charge includes
one additional unit C for the possibly exceptional epoch itself. -/
theorem reset {s : S} {a : A} (z : S) (legal : G.legal s a) :
    c.need s a - c.penalty ≤ c.score s a z + (G.k : Int) * c.rate z + c.reserve z := by
  have h := c.exceptional z legal
  have u := Int.mul_le_mul_of_nonneg_left
    (show (G.known s : Int) ≤ G.d by have := (G.capacity s).1; omega) c.nonneg
  have v := Int.mul_nonneg c.nonneg (Int.ofNat_nonneg (G.known z))
  unfold need penalty reserve
  rw [Int.mul_add, Int.mul_one]
  omega

private theorem positive (G : Model S I A) : 0 ≤ G.scale ∧ 0 ≤ G.den * G.den := by
  have h : 0 ≤ G.den := by unfold Model.den; omega
  exact ⟨Int.mul_nonneg h (Int.ofNat_nonneg G.Q), Int.mul_nonneg h h⟩

private theorem book {n : Nat} {R f k r b scale x g : Int} (pos : 0 ≤ scale)
    (localBound : g ≤ f + k + r)
    (tail : n * (R + scale * (k+r) + b) ≤ scale*x) :
    n * (R + scale*g + b) ≤ scale*(n*f+x) := by
  have h := Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul_of_nonneg_left localBound pos) (Int.ofNat_nonneg n)
  simp only [Int.mul_add, Int.add_mul, Int.mul_left_comm, Int.mul_comm, Int.mul_assoc] at h tail ⊢
  omega

/-- Fold a full slot, from its fixed choice through all mandatory probes.
The continuation score includes every subsequent choice on each leaf. -/
private theorem slot {tail : Outcome S} {k : Nat} {s root : S} {a : A} {t : List I}
    {R g : Int} {m : Nat} {w : Int} (pre : S → List I → Int)
    (initial : ∀ z, pre z [] = c.V z)
    (step : ∀ z i js, G.free z i →
      ((G.U : Int)+G.D)*pre z (i::js) ≤
        G.U*pre (G.hit z i) js + G.D*pre (G.miss z i) js)
    (next : ∀ z n x, tail z n x →
      n * (R + G.scale * ((k : Int)*c.rate z+c.reserve z) + G.den*G.den*c.V z) ≤ G.scale*x)
    (localBound : ∀ z, Advance G root t z →
      g ≤ c.score s a z + (k : Int)*c.rate z + c.reserve z)
    (tree : Batch G (c.afterSlot tail s a) root t m w) :
    m * (R + G.scale*g + G.den*G.den*pre root t) ≤ G.scale*w := by
  apply probes tree pre step (positive G).2
  rintro z n _ ⟨x, run, rfl⟩ grow
  rw [initial]
  exact book (positive G).1 (localBound z grow) (next z n x run)

/-- Optional stopping within an epoch. Each remaining action can use its
full history. Repeated applications of the one-bit bound pay for every
new test, including the last one, with no imposed stopping rule. -/
theorem slot_sum {tail : Outcome S} {R : Int} (h : c.bound tail R)
    {k : Nat} (len : k ≤ G.k) :
    ∀ s m w, c.slots tail k s m w →
      m * (R + G.scale*((k : Int)*c.rate s+c.reserve s) + G.den*G.den*c.V s) ≤
        G.scale*w := by
  induction k with
  | zero =>
    intro s m w run
    have x := h s m w run
    simp only [phi, Int.natCast_zero, Int.zero_mul, Int.zero_add, Int.add_assoc,
      Int.add_comm, Int.add_left_comm] at x ⊢
    exact x
  | succ k ih =>
    rintro s m w ⟨a, legal, tree⟩
    rw [Int.natCast_succ]
    exact c.slot (fun z _ => c.V z) (fun _ => rfl) (fun z i _ ok => c.probe z i ok)
      (ih (by omega)) (fun _ e => c.later legal (by omega) e) tree

/-- Average the two first-slot bounds. The *same* W occurs on both
sides of the split because the flag cannot affect the first action. -/
theorem drift {tail : Outcome S} {R : Int} (h : c.bound tail R) :
    c.bound (c.epoch tail) (R + c.goal) := by
  rintro s _ _ ⟨a, u, v, x, y, legal, copy, fresh, mass, rfl, rfl⟩
  have next := c.slot_sum h (Nat.le_refl G.k)
  have p := c.slot (fun z _ => c.V z) (fun _ => rfl) (fun z i _ ok => c.probe z i ok)
    next (fun _ e => c.opening legal e) copy
  have q := c.slot c.pre c.base c.first next (fun z _ => c.reset z legal) fresh
  apply blend (by have := G.redraw; omega) mass p q
  simp only [goal, phi, need, W, Model.scale, Model.den, Int.mul_add, Int.add_mul,
    Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-- The boundary term is independent of the time horizon. -/
theorem range (s : S) :
    -(G.den*G.den*(c.M : Int)) ≤ c.phi s ∧ c.phi s ≤ c.cap := by
  obtain ⟨a, b⟩ := positive G
  obtain ⟨lo, hi⟩ := c.bounded s
  have x := Int.mul_le_mul_of_nonneg_left lo b
  have y := Int.mul_le_mul_of_nonneg_left hi b
  have z := Int.mul_nonneg a c.nonneg
  have j := Int.mul_nonneg z (Int.ofNat_nonneg (G.known s))
  have u := Int.mul_le_mul_of_nonneg_left
    (show (G.known s : Int) ≤ G.d by have := (G.capacity s).1; omega) z
  rw [Int.mul_neg] at x
  unfold phi reserve cap
  rw [← Int.mul_assoc G.scale]
  omega

/-- Telescope from any initial marked state, keeping its actual
potential. Includes a last truncated stretch of copies. -/
theorem horizon (E : Nat) : c.bound (c.history E) (E*c.goal - c.cap) := by
  induction E with
  | zero =>
    intro s m w run
    have eq : w = 0 := run
    rw [eq, Int.mul_zero, Int.natCast_zero, Int.zero_mul]
    have h := (c.range s).2
    have x := Int.mul_le_mul_of_nonneg_left
      (show 0 - c.cap + c.phi s ≤ 0 by omega) (Int.ofNat_nonneg m)
    simpa only [Int.mul_zero] using x
  | succ E ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul,
      show (E : Int)*c.goal+c.goal-c.cap = (E : Int)*c.goal-c.cap+c.goal by omega]
    exact c.drift ih

/-- Divide by m·den·Q for positive total mass. With r = Q/(P+Q),
the mean score is at least E·H − E·r·C·(d+1) − 2M/r − C·d. -/
theorem finite {E m : Nat} {s : S} {w : Int} (tree : c.history E s m w) :
    m * (E * (G.scale*c.H - (G.Q : Int)*G.Q*c.C*(G.d+1 : Int)) -
      (2*G.den*G.den*c.M + G.scale*c.C*G.d)) ≤ G.scale*w := by
  apply Int.le_trans _ (c.horizon E s m w tree)
  apply Int.mul_le_mul_of_nonneg_left _ (Int.ofNat_nonneg m)
  have lo := (c.range s).1
  unfold goal penalty cap
  rw [← Int.mul_assoc ((G.Q : Int)*G.Q) c.C, Int.mul_assoc 2, Int.mul_assoc 2]
  rw [Int.mul_assoc G.den] at lo
  simp only [Int.mul_assoc]
  omega

end Certificate
end Routing.SpareDrift

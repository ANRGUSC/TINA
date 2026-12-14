import Std

/-!
Pathwise data-attempt accounting on a directed graph. Vertices, packet labels,
the choice of edge at each attempt, and initial and terminal queues are arbitrary.
The potential is zero at the sink and obeys a one-sided bound on legal hops.
The transition system abstracts scheduling, buffer limits and retry policies.
The balances apply to any restrictions of these events. Drain existence
uses unrestricted forwarding, and cycle replay uses unrestricted scheduling.
-/
namespace WorkLedger

universe u w

structure Network (V : Type u) where
  sink : V
  edge : V → V → Prop
  d : V → Nat
  atSink : d sink = 0
  bound : ∀ {x y}, edge x y → d x ≤ 1 + d y

variable {V : Type u} {P : Type w} {G : Network V}

/-- Project onto each vertex for its local queue. The scheduler may select any
    occurrence. A FIFO policy can restrict the prefix to other vertices. -/
abbrev Queues (V : Type u) (P : Type w) := List (V × P)

structure Book (V : Type u) (P : Type w) where
  offered : Queues V P := []
  lost : Queues V P := []
  delivered : Nat := 0
  attempts : Nat := 0
  failures : Nat := 0
  hops : List (V × V) := []

def Book.join (a b : Book V P) : Book V P :=
  ⟨a.offered ++ b.offered, a.lost ++ b.lost, a.delivered + b.delivered,
    a.attempts + b.attempts, a.failures + b.failures, a.hops ++ b.hops⟩

/-- A failed attempt retains the packet. A retry-limit discard is a failure
    followed by an eviction. A successful hop that meets a full queue records
    the packet at its *receiver*. No step duplicates a queued packet. -/
inductive Step (G : Network V) : Queues V P → Queues V P → Book V P → Prop where
  | accept {q x p} (src : x ≠ G.sink) :
      Step G q (q ++ [(x,p)]) { offered := [(x,p)] }
  | reject {q x p} (src : x ≠ G.sink) :
      Step G q q { offered := [(x,p)], lost := [(x,p)] }
  | evict {l r x p} :
      Step G (l ++ (x,p) :: r) (l ++ r) { lost := [(x,p)] }
  | fail {l r x y p} (src : x ≠ G.sink) (e : G.edge x y) :
      Step G (l ++ (x,p) :: r) (l ++ (x,p) :: r) { attempts := 1, failures := 1 }
  | forward {l r x y p} (src : x ≠ G.sink) (e : G.edge x y) (relay : y ≠ G.sink) :
      Step G (l ++ (x,p) :: r) ((l ++ r) ++ [(y,p)]) { attempts := 1, hops := [(x,y)] }
  | refuse {l r x y p} (src : x ≠ G.sink) (e : G.edge x y) (relay : y ≠ G.sink) :
      Step G (l ++ (x,p) :: r) (l ++ r) { attempts := 1, hops := [(x,y)], lost := [(y,p)] }
  | deliver {l r x p} (src : x ≠ G.sink) (e : G.edge x G.sink) :
      Step G (l ++ (x,p) :: r) (l ++ r)
        { attempts := 1, hops := [(x,G.sink)], delivered := 1 }

/-- A finite execution. The book is built from the events themselves. -/
inductive Run (G : Network V) : Queues V P → Queues V P → Book V P → Prop where
  | nil (q) : Run G q q {}
  | cons {q r s a b} : Step G q r a → Run G r s b → Run G q s (a.join b)

def total {α : Type u} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + total f xs

@[simp] theorem total_append {α : Type u} (f : α → Nat) (xs ys : List α) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp [total, ih, Nat.add_assoc]

def mass (G : Network V) (q : Queues V P) := total (fun z => G.d z.1) q

def excess (G : Network V) (h : V × V) := 1 + G.d h.2 - G.d h.1

def detours (G : Network V) (a : Book V P) := total (excess G) a.hops

/-- A certificate valid for one execution or a pool of independent executions. -/
structure Balance (G : Network V) (q r : Queues V P) (a : Book V P) : Prop where
  packets : a.delivered + a.lost.length + r.length = q.length + a.offered.length
  trials : a.attempts = a.failures + a.hops.length
  work : a.attempts + mass G a.lost + mass G r =
    mass G q + mass G a.offered + a.failures + detours G a
  legal : ∀ h ∈ a.hops, G.edge h.1 h.2

variable {q r s t : Queues V P} {a b : Book V P}

theorem Step.balance (h : Step G q r a) : Balance G q r a := by
  cases h <;> constructor <;>
    simp [mass, detours, excess, total, G.atSink] <;>
    first | assumption | omega | (rename_i e _; have := G.bound e; omega)
          | (rename_i e; have := G.bound e; rw [G.atSink] at this; omega)

theorem Balance.chain (h : Balance G q r a) (k : Balance G r s b) :
    Balance G q s (a.join b) := by
  obtain ⟨hp, ht, hw, he⟩ := h
  obtain ⟨kp, kt, kw, ke⟩ := k
  constructor
  · simp only [Book.join, List.length_append]
    omega
  · simp only [Book.join, List.length_append]
    omega
  · simp only [Book.join, mass, detours, total_append] at *
    omega
  · intro edge hm
    exact (List.mem_append.mp hm).elim (he edge) (ke edge)

theorem Run.balance (h : Run G q r a) : Balance G q r a := by
  induction h with
  | nil => constructor <;> simp [mass, detours, total]
  | cons e _ ih => exact e.balance.chain ih

/-- Add whole books before comparing efficiencies. No ordering between
    independent runs is assumed, and queue lengths may vary between runs. -/
theorem Balance.pool (h : Balance G q r a) (k : Balance G s t b) :
    Balance G (q ++ s) (r ++ t) (a.join b) := by
  obtain ⟨hp, ht, hw, he⟩ := h
  obtain ⟨kp, kt, kw, ke⟩ := k
  constructor
  · simp only [Book.join, List.length_append]
    omega
  · simp only [Book.join, List.length_append]
    omega
  · simp only [Book.join, mass, detours, total_append] at *
    omega
  · intro edge hm
    exact (List.mem_append.mp hm).elim (he edge) (ke edge)

/-- Progress is signed. A packet can be farther from the sink than an offer
    at height k, even if every legal edge satisfies the metric bound. -/
def progress (G : Network V) (k : Nat) (q : Queues V P) : Int :=
  ↑(k * q.length) - (mass G q : Int)

theorem progress_cons (k : Nat) (x : V) (p : P) :
    progress G k ((x,p) :: q) = ((k : Int) - G.d x) + progress G k q := by
  simp only [progress, List.length_cons, Nat.mul_add, Nat.mul_one, mass, total]
  omega

theorem progress_zero {k : Nat} (src : ∀ z ∈ q, G.d z.1 = k) :
    progress G k q = 0 := by
  induction q with
  | nil => simp [progress, mass, total]
  | cons z q ih =>
    obtain ⟨x, p⟩ := z
    have hx : G.d x = k := src (x,p) (by simp)
    rw [progress_cons, hx, ih (fun z hz => src z (by simp [hz]))]
    omega

/-- A change of potential, valid even with offers at different heights. -/
theorem Balance.shift (h : Balance G q r a) (k : Nat) :
    (a.attempts : Int) + progress G k q + progress G k a.offered =
    ↑(k * a.delivered) + progress G k a.lost + progress G k r +
      (a.failures : Int) + detours G a := by
  have n := congrArg (k * ·) h.packets
  simp only [Nat.mul_add] at n
  have w := h.work
  unfold progress
  omega

/-- This includes an arbitrary initial backlog. It specializes to a single
    source x by taking k = d(x), and to several sources of equal height. -/
theorem Balance.single (h : Balance G q r a) {k : Nat}
    (src : ∀ z ∈ a.offered, G.d z.1 = k) :
    (a.attempts : Int) + progress G k q =
    ↑(k * a.delivered) + progress G k a.lost + progress G k r +
      (a.failures : Int) + detours G a := by
  simpa only [progress_zero src, Int.add_zero] using h.shift k

/-- A hypothetical reliable drain using only edges of unit descent. -/
def Book.cost (a : Book V P) (G : Network V) (r : Queues V P) :=
  a.attempts + mass G r

def Book.output (a : Book V P) (r : Queues V P) := a.delivered + r.length

def Book.overhead (a : Book V P) (G : Network V) (k : Nat) : Int :=
  progress G k a.lost + (a.failures : Int) + detours G a

theorem Balance.flush (h : Balance G [] r a) {k : Nat}
    (src : ∀ z ∈ a.offered, G.d z.1 = k) :
    (a.cost G r : Int) = ↑(k * a.output r) + a.overhead G k := by
  have eq := h.single src
  simp only [Book.cost, Book.output, Book.overhead, progress, Nat.mul_add,
    List.length_nil, Nat.mul_zero] at *
  have empty : mass G ([] : Queues V P) = 0 := rfl
  omega

/-- A completed clean drain realizes exactly the hypothetical endpoint.
    Existence is separate since the one-sided metric condition need not
    provide even one outgoing edge. -/
theorem Balance.realize (h : Balance G r [] b) (noOffer : b.offered = [])
    (noLoss : b.lost = []) (reliable : b.failures = 0) (shortest : detours G b = 0) :
    (a.join b).attempts = a.cost G r ∧ (a.join b).delivered = a.output r := by
  have w := h.work
  have n := h.packets
  simp [noOffer, noLoss, reliable, shortest, mass, total] at w n
  simp [Book.join, Book.cost, Book.output, mass, w, n]

private theorem cancel_base {x y u v k : Nat} {a b : Int}
    (hx : (x : Int) = ↑(k * u) + a) (hy : (y : Int) = ↑(k * v) + b) :
    x * v < y * u ↔ a * (v : Int) < b * (u : Int) := by
  rw [← Int.ofNat_lt, Int.ofNat_mul, Int.ofNat_mul, hx, hy,
    Int.add_mul, Int.add_mul, Int.ofNat_mul, Int.ofNat_mul,
    Int.mul_right_comm (k : Int) (u : Int) (v : Int), Int.add_lt_add_iff_left]

/-- Compare ratios by cross multiplication. Positive reference output gives
    positive denominators on both sides. The algebra also holds at zero.
    The certificates can each be built by repeated applications of pool. -/
theorem budget (hp : Balance G [] r a) (ht : Balance G [] t b) {k saved : Nat}
    (psrc : ∀ z ∈ a.offered, G.d z.1 = k) (tsrc : ∀ z ∈ b.offered, G.d z.1 = k)
    (equal : a.offered.length = b.offered.length)
    (drops : b.lost.length = a.lost.length + saved) :
    a.cost G r * b.output t < b.cost G t * a.output r ↔
      a.overhead G k * (b.output t : Int) <
      b.overhead G k * (↑(b.output t + saved) : Int) := by
  have more : a.output r = b.output t + saved := by
    have np := hp.packets
    have nt := ht.packets
    simp only [List.length_nil, Book.output] at *
    omega
  rw [cancel_base (hp.flush psrc) (ht.flush tsrc), more]

/-- For equal boundary counts and potential, the boundary terms cancel.
    The two actual queues need not have the same packet labels. -/
theorem Balance.periodic (h : Balance G q r a) (size : q.length = r.length)
    (potential : mass G q = mass G r) :
    a.delivered + a.lost.length = a.offered.length ∧
    a.attempts + mass G a.lost = mass G a.offered + a.failures + detours G a := by
  have w := h.work
  have n := h.packets
  constructor <;> omega

theorem Book.assoc (a b c : Book V P) :
    (a.join b).join c = a.join (b.join c) := by
  simp [Book.join, Nat.add_assoc]

theorem Run.chain (h : Run G q r a) (k : Run G r s b) : Run G q s (a.join b) := by
  induction h with
  | nil => simpa [Book.join] using k
  | cons e _ ih => rw [Book.assoc]; exact .cons e (ih k)

/-- An exact return to the same queues allows arbitrary finite repetitions.
    Each witness is an execution under the abstract scheduling rules. -/
theorem Run.repeatCycle (h : Run G q q a) (n : Nat) :
    ∃ b, Run G q q b ∧ b.offered.length = n * a.offered.length ∧
      b.delivered = n * a.delivered ∧ b.lost.length = n * a.lost.length ∧
      b.attempts = n * a.attempts ∧ b.failures = n * a.failures ∧
      detours G b = n * detours G a ∧ mass G b.lost = n * mass G a.lost ∧
      mass G b.offered = n * mass G a.offered := by
  induction n with
  | zero => exact ⟨{}, .nil q, by simp [mass, detours, total]⟩
  | succ n ih =>
    obtain ⟨b, hb, ho, hy, hl, ht, hf, hd, hml, hmo⟩ := ih
    refine ⟨b.join a, hb.chain h, ?_⟩
    simp only [mass, detours] at hd hml hmo
    simp [Book.join, mass, detours, Nat.succ_mul, ho, hy, hl, ht, hf, hd, hml, hmo]

/-- A directed walk with the successful edges in traversal order. The whole
    hop list of a run can interleave walks of many packets. -/
inductive Walk (G : Network V) : V → V → List (V × V) → Prop where
  | refl (x) : Walk G x x []
  | step {x y z es} : G.edge x y → Walk G y z es → Walk G x z ((x,y) :: es)

variable {x y : V} {es : List (V × V)}

theorem Walk.telescope (h : Walk G x y es) :
    es.length + G.d y = G.d x + total (excess G) es := by
  induction h with
  | refl => simp [total]
  | step e _ ih =>
    have le := G.bound e
    simp only [List.length_cons, total, excess] at *
    omega

/-- Every step of a closed walk is paid in the excess term, including
    the descending steps whose own local contribution can be zero. -/
theorem Walk.cycle (h : Walk G x x es) : total (excess G) es = es.length := by
  have := h.telescope
  omega

def Graded (G : Network V) (es : List (V × V)) : Prop :=
  ∀ e ∈ es, G.d e.1 = 1 + G.d e.2

theorem zero_iff_graded (legal : ∀ e ∈ es, G.edge e.1 e.2) :
    total (excess G) es = 0 ↔ Graded G es := by
  induction es with
  | nil => simp [total, Graded]
  | cons e es ih =>
    have le := G.bound (legal e (by simp))
    have tail := ih (fun f hf => legal f (by simp [hf]))
    have split : Graded G (e :: es) ↔ G.d e.1 = 1 + G.d e.2 ∧ Graded G es := by
      constructor
      · exact fun H => ⟨H e (by simp), fun f hf => H f (by simp [hf])⟩
      · rintro ⟨hd, rest⟩ f hf
        rcases List.mem_cons.mp hf with rfl | hm
        · exact hd
        · exact rest f hm
    have head : excess G e = 0 ↔ G.d e.1 = 1 + G.d e.2 := by
      unfold excess
      omega
    rw [split, ← tail, total, Nat.add_eq_zero_iff, head]

theorem Balance.graded (h : Balance G q r a) :
    detours G a = 0 ↔ Graded G a.hops := zero_iff_graded h.legal

theorem Walk.graded (h : Walk G x y es) :
    es.length + G.d y = G.d x ↔ Graded G es := by
  have legal : ∀ e ∈ es, G.edge e.1 e.2 := by
    induction h with
    | refl => simp
    | step e _ ih =>
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hm
      · exact e
      · exact ih f hm
  rw [← zero_iff_graded legal, h.telescope]
  omega


/-- A reliable drain can be constructed when every non-sink has a unit
    descent. The drain scheduler takes the first packet each time. This
    construction presumes forwarding is available, with no capacity veto. -/
theorem drain_exists
    (down : ∀ x, x ≠ G.sink → ∃ y, G.edge x y ∧ G.d x = 1 + G.d y)
    (resident : ∀ z ∈ q, z.1 ≠ G.sink) :
    ∃ b, Run G q [] b ∧ b.offered = [] ∧ b.lost = [] ∧
      b.failures = 0 ∧ detours G b = 0 := by
  generalize hn : mass G q = n
  induction n using Nat.strongRecOn generalizing q with
  | ind n ih =>
    cases q with
    | nil => exact ⟨{}, .nil _, by simp [detours, total]⟩
    | cons z q =>
      obtain ⟨x,p⟩ := z
      obtain ⟨hx, rest⟩ := List.forall_mem_cons.mp resident
      obtain ⟨y, e, grade⟩ := down x hx
      obtain ⟨r, a, step, valid, smaller, ho, hl, hf, hd⟩ :
          ∃ (r : Queues V P) (a : Book V P), Step G ((x,p) :: q) r a ∧
            (∀ z ∈ r, z.1 ≠ G.sink) ∧ mass G r < n ∧ a.offered = [] ∧
            a.lost = [] ∧ a.failures = 0 ∧ detours G a = 0 := by
        simp only [mass, total, grade] at hn
        by_cases hy : y = G.sink
        · subst y
          refine ⟨q, _, Step.deliver (l := []) (r := q) (p := p) hx e, rest, ?_, ?_⟩
          · unfold mass
            omega
          · simp [detours, total, excess, grade]
        · refine ⟨q ++ [(y,p)], _, Step.forward (l := []) (r := q) (p := p) hx e hy,
            List.forall_mem_append.mpr ⟨rest, by simp [hy]⟩, ?_, ?_⟩
          · simp only [mass, total_append, total]
            omega
          · simp [detours, total, excess, grade]
      obtain ⟨b, run, bo, bl, bf, bd⟩ := ih (mass G r) smaller valid rfl
      refine ⟨a.join b, .cons step run, ?_⟩
      unfold detours at hd bd
      simp [Book.join, detours, ho, hl, hf, hd, bo, bl, bf, bd]

end WorkLedger

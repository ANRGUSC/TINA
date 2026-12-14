import Sea.Three

/-!
# Keep the order of most recent tests

Stable partition moves the relays that just tried an exit to the front.
Priority only breaks ties between vacant relays when the installed relay
is full. The certificate is checked for every ordering on entry.
-/

namespace Routing.Recency
open Three Epoch

abbrev Order := Fin 6

def lanes : Order → List A
  | 0 => [0,1,2]
  | 1 => [0,2,1]
  | 2 => [1,0,2]
  | 3 => [1,2,0]
  | 4 => [2,0,1]
  | _ => [2,1,0]

def encode : List A → Order
  | [0,1,2] => 0
  | [0,2,1] => 1
  | [1,0,2] => 2
  | [1,2,0] => 3
  | [2,0,1] => 4
  | _ => 5

def promote (o : Order) (q : M) :=
  ((lanes o).filter q) ++ (lanes o).filter (fun i => !q i)

private theorem stable_check : ∀ o : Order, ∀ a b c : Bool,
    lanes (encode (promote o (bits a b c))) = promote o (bits a b c) := by
  decide

theorem stable (o : Order) (q : M) :
    lanes (encode (promote o q)) = promote o q := by
  have h := stable_check o (q 0) (q 1) (q 2)
  rw [eta] at h
  exact h

structure Memory where
  old : A
  q : M
  order : Order

def pick (h : Memory) : A :=
  if !h.q h.old then h.old
  else ((lanes h.order).find? (fun i => !h.q i)).getD h.old

/-- Pre-service occupancy determines priority. It is known from the
previous queues and the action, without looking at the actual mask. -/
def step (h : Memory) (x : M) : Memory :=
  let s : State 3 := {old := h.old, q := h.q}
  let e := {lane := pick h, live := x : Event 3}
  ⟨e.lane, (slot s e).q, encode (promote h.order (admitted s e))⟩

def fee (h : Memory) : Nat := if h.old = pick h then (h.q h.old).toNat else 1

theorem fee_loss (h : Memory) (s : State 3) (x : M) (ho : s.old = h.old) (hq : s.q = h.q) :
    (slot s ⟨pick h, x⟩).loss = s.loss + fee h := by
  rw [slot_loss, ho, hq]
  by_cases e : h.old = pick h <;> simp [fee, e]

def rule : Sender Memory where
  start := ⟨0, fun _ => false, 0⟩
  next h x := step (step (step h x) x) x
  drop h x := fee h + fee (step h x) + fee (step (step h x) x)
  credit h x := (!x (pick (step (step h x) x))).toNat

def Sample (o : Order) (i : A) (q x : M) : Prop :=
  let h : Memory := ⟨i,q,o⟩
  let t := rule.next h x
  (t.q t.old).toNat ≤ rule.credit h x ∧
    rule.adjusted t x ≤ rule.credit h x + base x

instance (o : Order) (i : A) (q x : M) : Decidable (Sample o i q x) := by
  unfold Sample
  infer_instance

def DropBound (o : Order) (i : A) (q : M) : Prop :=
  law.total (rule.adjusted ⟨i,q,o⟩) ≤ 22 + 32 * (q i).toNat

instance (o : Order) (i : A) (q : M) : Decidable (DropBound o i q) := by
  unfold DropBound
  infer_instance

set_option maxHeartbeats 18000000 in
private theorem sample_check : ∀ o : Order, ∀ i : A, ∀ a b c d e f : Bool,
    Sample o i (bits a b c) (bits d e f) := by decide

set_option maxHeartbeats 18000000 in
private theorem bound_check : ∀ o : Order, ∀ i : A, ∀ a b c : Bool,
    DropBound o i (bits a b c) := by decide

theorem sample (h : Memory) (x : M) : Sample h.order h.old h.q x := by
  have r := sample_check h.order h.old (h.q 0) (h.q 1) (h.q 2) (x 0) (x 1) (x 2)
  rw [eta, eta] at r
  exact r

theorem drop_bound (h : Memory) : DropBound h.order h.old h.q := by
  have r := bound_check h.order h.old (h.q 0) (h.q 1) (h.q 2)
  rw [eta] at r
  exact r

theorem checked : rule.Checked where
  same h x := (sample h x).2
  fresh h x := by
    let t := rule.next h x
    have hw : (t.q t.old).toNat ≤ rule.credit h x := (sample h x).1
    exact Nat.le_trans (drop_bound t) (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _)
  first := by decide

end Routing.Recency

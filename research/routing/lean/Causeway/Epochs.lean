import Sea.Odds
import Sea.Recency

/-!
# Three-slot routing with carried queues

At the entrance to traffic we can fix all monitoring coins. If that
boundary redraws, the first command is independent of the new mask.
If it copies, even an arbitrary function of that mask is allowed.
Every later command may use the complete past. A real observation
calendar restricts the set of programs, not the packet transitions.
-/

namespace Routing.Epochs

open Three Recency Decision Renewal Odds

abbrev S := Sender.Pair Memory
abbrev P := rule.joint
abbrev Strategy := Policy S A M

theorem long_run (c r n : Nat) (α : M → A) (π : Strategy)
    (h : (c+r)*7 < n*r*8) :
    P.totalG c r n α π < P.totalR c r n α π :=
  (Sender.certificate checked).strict c r n α π (by decide) h

/-- Allow a distinct policy for either value of the entering flag.
It can also depend on the first mask if there was no fresh draw. -/
structure Program where
  firstCopy : M → A
  firstDraw : A
  later : Bool → Strategy

def initial (a : Program) (b : Bool) : M → A :=
  if b then fun _ => a.firstDraw else a.firstCopy

def held (a : Program) (bs : List Bool) : Nat :=
  withEntry P.flagsR (initial a) a.later bs

def sender (bs : List Bool) : Nat :=
  P.flagsG bs.tail (fun _ => 0) (fun _ _ => 0)

private theorem tail_equal (bs : List Bool) (π τ : Strategy) (s z : S)
    (h k : List (A × M)) (eqx : s.last = z.last) (eqm : s.input = z.input) :
    P.flagTail π P.localCost bs s h = P.flagTail τ P.localCost bs z k := by
  induction bs generalizing s z h k with
  | nil => rfl
  | cons b bs ih =>
    rw [Process.flagTail, Process.flagTail]
    have old : P.old s = P.old z := eqx
    rw [old]
    apply congrArg (P.branch _ _ _)
    funext m
    have a : rule.after s = rule.after z := by simp only [Sender.after, eqx, eqm]
    have d : P.localCost s (π s h) m = P.localCost z (τ z k) m :=
      congrArg (fun x => rule.drop x m) a
    rw [d, ih (P.step s (π s h) m) (P.step z (τ z k) m) _ ((τ z k,m)::k) rfl a]

theorem sender_independent (bs : List Bool) (α β : M → A) (π τ : Strategy) :
    P.flagsG bs α π = P.flagsG bs β τ := by
  unfold Process.flagsG Process.flags
  apply P.law.total_congr
  intro m _
  rw [tail_equal bs π τ (P.start (α m) m) (P.start (β m) m) _ [(β m,m)] rfl rfl]
  rfl

theorem redraw_advantage (a : Program) (bs : List Bool) (hk : 0 < bs.count true) :
    sender bs < held a bs := by
  cases bs with
  | nil => simp at hk
  | cons b bs =>
    change P.flagsG bs (fun _ => 0) (fun _ _ => 0) <
      P.flagsR bs (initial a b) (a.later b)
    rw [sender_independent bs _ (initial a b) _ (a.later b)]
    apply (Sender.certificate checked).enter_strict b bs _ _ 15 _ (by decide)
      (by decide) (by decide) hk
    intro hb
    subst b
    exact Sender.blind checked a.firstDraw

variable {Z B : Type}

def averaged (μ : Law Z) (f : Z → Statistic) (bs : List Bool) :=
  μ.total (fun z => f z bs)

/-- Choose the best entire rule independently at each of two redraw
odds x/D < y/D. The distribution of the initialization seed is fixed
across the evaluations. Programs may depend on the seed. The local
statistic is independent of the remote program. -/
theorem optimal_odds [Nonempty B] (n D x y : Nat) (μ : Law Z)
    (program : B → Z → Program) (hm : 0 < μ.mass) (hd : 0 < D) (hxy : x < y) :
    let G := averaged μ (fun _ => sender)
    let R := fun i => averaged μ (fun z => held (program i z))
    least (fun i => mixFlags D x (n+1) (R i)) + mixFlags D y (n+1) G <
    least (fun i => mixFlags D y (n+1) (R i)) + mixFlags D x (n+1) G := by
  apply flag_minimum _ _ _ _ _ _ (Nat.succ_pos n) hd hxy
  intro i bs _ hk
  have q : μ.total (fun _ => sender bs + 1) ≤
      μ.total (fun z => held (program i z) bs) :=
    μ.total_le (fun z _ => redraw_advantage _ bs hk)
  rw [Law.total_add] at q
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hm) q

end Routing.Epochs

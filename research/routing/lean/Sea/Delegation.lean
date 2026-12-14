import Sea.StrictForecast
import Sea.Remote

/-!
# Holding a forwarding program rather than holding a port

The program is installed before the burst. It receives no further controller
messages. Each step reads only a clock, its memory, its choice and one ACK.
-/

namespace Delegation

open Forecast

structure Program (M : Type) where
  select : Nat → M → Bool
  update : Nat → M → Bool → Bool → M

variable {M : Type}

/-- Outcomes are evaluated by the environment. The new sign is not an
argument to either method. -/
def execute (g : Program M) (t : Nat) (state : M) : List Bool → List Routing.Slot
  | [] => []
  | z::zs =>
    let a := g.select t state
    let success := decide (a = z)
    service (some a) z :: execute g (t+1) (g.update t state a success) zs

def add (h : History) (z : Bool) : History := ⟨z, h.now :: h.older⟩

def append (h : History) (zs : List Bool) := zs.foldl add h

theorem recover (zs : List Bool) (h : History) :
    rewind zs.length (append h zs) = h := by
  induction zs generalizing h with
  | nil => rfl
  | cons z zs ih =>
    change rewind (zs.length+1) (append (add h z) zs) = h
    rw [rewind_add, ih]
    rfl

/-- Store the reconstructed prefix to implement any full-past strategy. -/
def install (p : Nat → History → Bool) : Program History :=
  ⟨p, fun _ h a success => add h (Remote.decode a success)⟩

/-- For every sequence of signs the same installed code realizes the
full-past actions, even if signs have no probabilistic law. -/
theorem simulation (p : Nat → History → Bool) (zs : List Bool) (t : Nat) (h : History) :
    execute (install p) t h zs =
      events (fun j u => some (p j u)) zs.length t (append h zs) := by
  induction zs generalizing t h with
  | nil => rfl
  | cons z zs ih =>
    rw [List.length_cons, events, ← List.length_cons, recover (z::zs) h]
    change service (some (p t h)) z ::
      execute (install p) (t+1) (add h (Remote.decode (p t h) (decide (p t h = z)))) zs =
      service (some (p t h)) (rewind zs.length (append (add h z) zs)).now ::
        events (fun j u => some (p j u)) zs.length (t+1) (append (add h z) zs)
    rw [Remote.decode_correct, ih, recover]
    rfl

/-- A single stored bit suffices for the reference policy. Stay after
a success and change after a failure. -/
def localRule : Program Bool :=
  ⟨fun _ port => port, fun _ _ => Remote.decode⟩

theorem local_trace (zs : List Bool) (t : Nat) (h : History) :
    execute localRule t h.now zs =
      events ack zs.length t (append h zs) := by
  induction zs generalizing t h with
  | nil => rfl
  | cons z zs ih =>
    rw [List.length_cons, events, ← List.length_cons, recover (z::zs) h]
    change service (some h.now) z ::
      execute localRule (t+1) (Remote.decode h.now (decide (h.now = z))) zs =
      service (some h.now) (rewind zs.length (append (add h z) zs)).now ::
        events ack zs.length (t+1) (append (add h z) zs)
    rw [Remote.decode_correct, recover]
    exact congrArg (List.cons _) (ih (t+1) (add h z))

theorem metrics (zs : List Bool) (t : Nat) (h : History) (k : Nat) :
    let x := execute localRule t h.now zs
    let y := events ack zs.length t (append h zs)
    Routing.drops k x = Routing.drops k y ∧
      Routing.delivered k x = Routing.delivered k y ∧
      Routing.attempts k x = Routing.attempts k y := by
  simp only [local_trace, and_self]

end Delegation

import Std

/-! A finite directed graph with integer pressure penalties.
Each internal move has a strictly positive penalty. A live exit
has a nonnegative penalty and does not consume space at the sink. -/
namespace Pressure

abbrev Q (V : Type) := V → Nat

structure Net (V : Type) where
  nodes : List V
  distinct : nodes.Nodup
  complete : ∀ v, v ∈ nodes
  cap : Q V
  edge : V → V → Nat → Prop
  positive : ∀ {u v h}, edge u v h → 0 < h
  outlet : V → Nat → Prop

variable {V : Type} [DecidableEq V]

def Below (a b : Q V) : Prop := ∀ i, a i ≤ b i

def mass (G : Net V) (q : Q V) : Nat := (G.nodes.map q).sum

def energy (G : Net V) (q : Q V) : Nat := mass G (fun i => q i * q i)

def inc (q : Q V) (u : V) : Q V := fun i => if i = u then q i + 1 else q i

def dec (q : Q V) (u : V) : Q V := fun i => if i = u then q i - 1 else q i

inductive Step (G : Net V) (live : Bool) (q : Q V) : Q V → Prop
| hop {u v h} (edge : G.edge u v h) (space : q v < G.cap v)
    (gate : q v + h < q u) : Step G live q (inc (dec q u) v)
| out {u h} (openExit : live = true) (port : G.outlet u h)
    (gate : h < q u) : Step G live q (dec q u)

def Stable (G : Net V) (live : Bool) (q : Q V) : Prop :=
  ∀ r, ¬ Step G live q r

/-- Last parameter counts exits across the entire schedule. -/
inductive Run (G : Net V) (live : Bool) : Q V → Q V → Nat → Prop
| refl {q : Q V} : Run G live q q 0
| more {q r z : Q V} {n : Nat} (step : Step G live q r)
    (tail : Run G live r z n) : Run G live q z (mass G q - mass G r + n)

end Pressure

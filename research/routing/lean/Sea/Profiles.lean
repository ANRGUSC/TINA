import Sea.OrderBounds

namespace Pressure

variable {V : Type} [DecidableEq V]

/-- Least internally stable queue vector with source full, starting at zero. -/
structure Peak (G : Net V) (s : V) (e : Q V) : Prop where
  valid : Below e G.cap
  stable : Stable G false e
  full : e s = G.cap s
  least : ∀ {q}, Below q G.cap → Stable G false q → q s = G.cap s → Below e q

/-- Greatest stable queue vector with exits open, from the full capacity box. -/
structure Base (G : Net V) (b : Q V) : Prop where
  valid : Below b G.cap
  stable : Stable G true b
  greatest : ∀ {q}, Below q G.cap → Stable G true q → Below q b

end Pressure

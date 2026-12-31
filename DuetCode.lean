import DuetGroups

namespace Seven.PositiveBridge
structure Triple where
  c : WholeGate.Code
  allow : Nat
  g : Group
deriving Inhabited

abbrev Triple.unit (d : Triple) := d.c.unit
abbrev Triple.limit (d : Triple) := d.c.cap
abbrev Triple.price (d : Triple) := Dense.price d.c.p

end Seven.PositiveBridge

import FourCheck
import NearSweep

namespace Seven.Except
open WholeGate LowLoss.Near Slab

def ordinary (c d : Int) :=
  0 ≤ d ∧ 26 ≤ c+4*d ∧ 3*c+8*d ≤ 174 ∧
   ((d ≤ 4 ∧ 14 ≤ c) ∨ (5 ≤ d ∧ 4 ≤ c ∧ 31 ≤ c+4*d ∧ (d=5 → 16 ≤ c)))
  deriving Decidable

def adjust (c : Code) (h : Nat) :=
  { c with unit := c.unit-26*h, numbers := c.numbers.map (LowFour.trim (5*h)) }

def minimum : List Nat → Nat
  | [] => 0
  | [a] => a
  | a::b::xs => min a (minimum (b::xs))

def amount (s : Bits) (p : Nat → Nat) : Int :=
  let ps := ((List.range 720).filter (contains s)).map p
  (ps.sum:Int) - minimum ps

def predicate (c : Code) (h : Nat) (rest : Bits → Nat → Nat → Bool)
    (s : Bits) (C B g : Nat) :=
  decide (g + 5*h*B ≤ 1 + 26*h*(C-1) + 5*h) ||
  decide (¬ordinary C (5*(C:Int)+1-B)) ||
  decide (amount s c.p ≤ (c.unit:Int)*((C:Int)-1)) ||
  rest s C B

def close (c : Code) (h : Nat) (rest : Bits → Nat → Nat → Bool) :=
  decide (26*h ≤ c.unit) &&
  checkUpTo (adjust c h) 57 (predicate c h rest)
end Seven.Except

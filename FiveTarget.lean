import BandSweep
namespace Seven.Cost137.Fifth
open WholeGate

def room5 (p : Code) (s : Int) :=
  p.unit*((p.rows:Int)+5-137)+p.total-(5-(p.pieces:Int))*p.cap-s*p.excess

def allowed (all : Bool) (m y : Nat) : Int :=
  if m=2 then 7 else if 9 ≤ y then 31
  else if 7 ≤ y then (if all then 27 else 25)
  else if 5 ≤ y then (if all then 17 else 15)
  else if 4 ≤ y then 12 else if 2 ≤ y then 7 else -1

def region (all : Bool) (fee rise c size gas : Nat) :=
  decide ((all=false ∧ c<4) ∨ 5*c+1 < size ∨ (c < 14 ∧ 5*c+1 < size+5) ∨
     gas+rise*(c-1) ≤ 1+fee)

def raised (c : Code) (rise : Nat) := {c with unit := c.unit + rise}

def bound (all : Bool) (c : Code) (t : Nat) :=
  let d := t/47
  LowLoss.Band.checkUpTo (raised c d) 47 (region all t d)

def fits (all : Bool) (c : Code) : Bool :=
  let b := allowed all c.pieces c.score
  let t := room5 c b
  decide (b<0) || decide ((c.cap:Int) < t) ||
    (decide (0<t) && bound all c (t-1).toNat)

def tags (c : Code) := (c.mask,c.rows,c.score,c.pieces)
end Seven.Cost137.Fifth

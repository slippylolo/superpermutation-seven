import BandSweep
namespace Seven.Cost137.Fourth
open WholeGate

def room4 (p : Code) (s : Int) :=
  p.unit*((p.rows:Int)+4-137)+p.total-(4-(p.pieces:Int))*p.cap-s*p.excess

def allowed (m r y : Nat) : Int :=
  let x : Int := y
  if m=2 then (if r=32 then 1 else -1)
  else if y<3 then -1
  else if 32 ≤ r+y+1 then max (2*x+6) (4*x-8)
  else 3*x-8

def region (fee rise c size gas : Nat) :=
  decide (5*c+1 < size ∨ (c < 14 ∧ 5*c+1 < size+5) ∨
     gas+rise*(c-1) ≤ 1+fee)

def raised (c : Code) (rise : Nat) := {c with unit := c.unit + rise}

def bound (c : Code) (t : Nat) :=
  let d := t/53
  LowLoss.Band.checkUpTo (raised c d) 53 (region t d)

def fits (c : Code) : Bool :=
  let b := allowed c.pieces c.rows c.score
  let t := room4 c b
  decide (b<0) || decide ((c.cap:Int) < t) ||
    (decide (0<t) && bound c (t-1).toNat)

def tags (c : Code) := (c.mask,c.rows,c.score,c.pieces)
end Seven.Cost137.Fourth

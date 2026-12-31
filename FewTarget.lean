import BandSweep
namespace Seven.Cost137.Few
open WholeGate

def roomK (k : Nat) (p : Code) (s : Int) :=
  p.unit*((p.rows:Int)+(k:Int)-137)+p.total-((k:Int)-(p.pieces:Int))*p.cap-s*p.excess

def allowed (k m r y : Nat) : Int :=
  if m≠1 then -1 else if k=2 then (y:Int)-8
  else if r=27 ∧ y=12 then 28 else 2*(y:Int)-8

def region (fee rise c size gas : Nat) :=
  decide (5*c+1 < size ∨ (c < 14 ∧ 5*c+1 < size+5) ∨
     gas+rise*(c-1) ≤ 1+fee)

def raised (c : Code) (rise : Nat) := {c with unit := c.unit + rise}

def bound (c : Code) (t : Nat) :=
  let d := t/65
  LowLoss.Band.checkUpTo (raised c d) 65 (region t d)

def fits (k : Nat) (c : Code) : Bool :=
  let b := allowed k c.pieces c.rows c.score
  let t := roomK k c b
  decide (b<0) || decide ((c.cap:Int) < t) ||
    (decide (0<t) && bound c (t-1).toNat)

def tags (c : Code) := (c.mask,c.rows,c.score,c.pieces)
end Seven.Cost137.Few

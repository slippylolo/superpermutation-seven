import BandSweep
namespace Seven.Cost137.Six
open WholeGate

def room6 (p : Code) (f s : Int) :=
  p.unit*((p.rows:Int)+6-137)+f-(6-(p.pieces:Int))*p.cap-s*p.excess

def allowed (m y : Nat) : Int :=
  if 7 ≤ y then 25 else if m=2 ∨ 3 ≤ y then 15 else if 2 ≤ y then 14 else 5

def region (fee c size gas : Nat) :=
  decide (5*c+1 < size ∨ (c < 14 ∧ 5*c+1 < size+5) ∨ gas ≤ 1+fee)

def fits (c : Code) : Bool :=
  let t := room6 c c.total (allowed c.pieces c.score)
  decide ((c.cap:Int) < t) ||
    (decide (0<t) && LowLoss.Band.checkWith c (region (t-1).toNat))

def alike (a b : Code) :=
  decide (a.mask=b.mask ∧ a.rows=b.rows ∧ a.score=b.score ∧ a.pieces=b.pieces)

def accept (alts : List Code) (d : Code) := !d.mixed || alts.any (alike d) || fits d
end Seven.Cost137.Six

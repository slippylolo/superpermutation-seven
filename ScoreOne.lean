import Strict
namespace Seven.PositiveBridge
open WholeGate

def singletonScore (c : Code) (value : Int) (t : Nat) :=
  decide (5 ≤ t → (c.unit:Int)*136 + 36000 ≤
    c.unit*(c.rows+(t:Int)-1) + value - ((t:Int)-1)*c.cap - ((t:Int)-5)*c.excess)

def onceGuard (c : Code) :=
  if c.mixed && c.pieces == 1 && c.score == 1 && (c.rows == 18 || c.rows == 22) then
    (List.range 110).all (singletonScore c c.total) && Strict.verify c 36000
  else true

end Seven.PositiveBridge

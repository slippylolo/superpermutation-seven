import Ferris
import Strict
namespace Seven.PositiveBridge
open WholeGate

def twinScore (c : Code) (value : Int) (t : Nat) :=
  let s := (c.score:Int) + ((t:Int)-2)*3-7
  decide (0 ≤ s → 2 ≤ t → (c.unit:Int)*136 + 3 ≤
    c.unit*(c.rows+(t:Int)-1) + value - ((t:Int)-2)*c.cap - s*c.excess)

def twin (c : Code) :=
  c.pieces != 2 || ((List.range 110).all (twinScore c c.total) && (Ferris.FastSweep.checkCard c [] 3 0 0 || Strict.verify c 3))

end Seven.PositiveBridge

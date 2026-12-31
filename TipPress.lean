import Medium
import SevenPlus.PairIDs

namespace Seven.PositiveBridge
open WholeGate

def tipPeak (z : Pairs.Pair) := min (Pairs.drift (Pairs.left z.a)) (Pairs.drift (Pairs.right z.b z.k))
def windowTest (own : List Code) (c : Code) (w : Int) :=
  let d := if w ≤ 0 then c.unit-((-w).toNat/28+1) else c.unit
  let W := max 1 w.toNat
  decide (0 < W ∧ d ≤ c.unit ∧ (W:Int) ≤ w + 28*((c.unit:Int)-d)) &&
    tryEscape own c d W

def tipGuard (own : List Code) (c : Code) :=
  let v := tipPeak (Pairs.decode c.score)
  if 23 ≤ v then windowTest own c (if 28 ≤ v then (c.cap:Int)-c.unit+1 else 1) else true
end Seven.PositiveBridge

import Ferris
import Escape
namespace Seven.PositiveBridge
open WholeGate

def maxReserve (c : Code) (t : Nat) :=
  (c.score:Int) + ((t:Int)-1)*max 3 (c.score:Int)-7

def gap (c : Code) (t : Nat) (s value : Int) :=
  (c.unit:Int)*(c.rows+(t:Int)-1) + value - ((t:Int)-1)*c.cap - s*c.excess - c.unit*136

def mediumFloor (c : Code) :=
  let t := if 7 ≤ c.score then 1 else if 4 ≤ c.score then 2 else 3
  gap c t (maxReserve c t) c.total

def accepted (own : List Code) (n m : Nat) :=
  own.any (fun a => n == a.rows && m == a.mask)

def tryEscape (own : List Code) (c : Code) (d W : Nat) :=
  let test := { c with unit := d }
  Ferris.FastSweep.checkCard c own ((W:Int)-28*((c.unit:Int)-d)) 0 0 ||
    (Strict.verify test W || Escape.verify (accepted own) test W)

def mediumTest (own : List Code) (c : Code) :=
  let w := mediumFloor c
  let d := if w ≤ 0 then c.unit-((-w).toNat/28+1) else c.unit
  let W := max 1 w.toNat
  let value := c.total
  decide (0 < W ∧ d ≤ c.unit ∧ (W:Int) ≤ w + 28*((c.unit:Int)-d)) &&
    (List.range 110).all (fun t =>
      let s := maxReserve c t
      decide (1 ≤ t → 0 ≤ s → w ≤ gap c t s value)) &&
    tryEscape own c d W

def guardMedium (own : List Code) (c : Code) :=
  if c.mixed && c.pieces == 1 && c.rows >= 18 && c.rows <= 28 && c.score >= 2 then
    mediumTest own c
  else true

end Seven.PositiveBridge

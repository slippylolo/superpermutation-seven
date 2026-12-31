import HighWalk
namespace Seven.PositiveBridge.High
open WholeGate

def masked (f : Code) := Fast.tag f.p ∘ Index.cls
def floorPrice (f : Code) (i : Nat) := if i = 720 then f.score else max f.score (f.p i)
def raised (f : Code) := Fast.table f.unit f.cap (masked f) (floorPrice f)

def saves (f : Code) : Bool :=
  if f.score=0 then true else
  let t := Sole.stored (raised f)
  (List.range 5040).all fun v => Fast.scan t 0 720 v 0 0 0

def payable (f : Code) : Bool := f.payable && f.excess == 0 && saves f

def better (f : Code) : Bool := payable f &&
  decide ((137:Int)*f.unit + f.cap < (f.unit:Int)*(f.rows+1) + f.total + f.score)

def low (cs : List Code) : Bool :=
  walk (Sole.stored plain) 142 27 (book cs) 27 0 true 0 0 0 [] && cs.all better
end Seven.PositiveBridge.High

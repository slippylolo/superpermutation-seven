import SevenPlus.FrontTest
import SevenPlus.EndTest

namespace Seven.ExtendFront
open EndNames EndCost

def target (d : Code) (n : Nat) (D : Int) := d.x + if D+(n:Int) ≤ 165 then (d.c.score:Int) else 0

def stop (d : Code) (n f : Nat) (s D : Int) : Bool :=
  decide (n ≤ d.cost ∨ n < 31 ∨ D < 38+(f:Int) ∨ n+f > 137 ∨ s ≤ target d n D)

@[specialize] def runSteps (d : Code) (go : Follow) (u : Nat) (s D : Int) (n f : Nat) : List Step → Bool
  | [] => true
  | r::rs =>
    if s+r.top ≤ d.x then true
    else
      let y := D+r.drift
      let m := n+r.cost
      let a := f+r.five
      ((r.cost==2 && D ≤ 26) || !(Front.good m a y) || (u &&& r.mask != 0) ||
        go r.next (u ||| r.mask) (s+r.cash) y m a) &&
        runSteps d go u s D n f rs

def walk (d : Code) (mm : LongScan.Memo (List Step)) : Nat → Follow
  | 0 => fun _ _ s D n f => stop d n f s D
  | k+1 => fun z u s D n f => stop d n f s D &&
      runSteps d (walk d mm k) u s D n f (mm.read z)

def test (d : Code) (g : Graph) (rounds : Nat) :=
  let mm := menus g (ceilings g rounds).read
  walk d mm 137 (Front.finalNode d.label) g.fixed 0 (d.ceiling+d.offset) d.cost (count d.label)

def valid (d : Code) :=
  let g := Front.graph d
  generic g && test d g 4
end Seven.ExtendFront

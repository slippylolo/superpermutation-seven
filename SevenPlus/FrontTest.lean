import SevenPlus.FrontGraph
import SevenPlus.EndTest

namespace Seven.Front
open EndNames EndCost

def target (n : Nat) (D : Int) := -85000 + if D+(n:Int) ≤ 165 then (26000:Int) else 0

def stop (n f : Nat) (s D : Int) : Bool :=
  decide (n < 31 ∨ D < 38+(f:Int) ∨ n+f > 137 ∨ s ≤ target n D)

def good (n f : Nat) (D : Int) :=
  decide (0 < D ∧ n+f ≤ 137 ∧ 38+f ≤ D+budget.read (137-n-f))

@[specialize] def runSteps (go : Follow) (u : Nat) (s D : Int) (n f : Nat) : List Step → Bool
  | [] => true
  | r::rs =>
    if s+r.top ≤ -85000 then true
    else
      let y := D+r.drift
      let m := n+r.cost
      let a := f+r.five
      ((r.cost==2 && D ≤ 26) || !(good m a y) || (u &&& r.mask != 0) ||
        go r.next (u ||| r.mask) (s+r.cash) y m a) &&
        runSteps go u s D n f rs

def walk (mm : LongScan.Memo (List Step)) : Nat → Follow
  | 0 => fun _ _ s D n f => stop n f s D
  | k+1 => fun z u s D n f => stop n f s D &&
      runSteps (walk mm k) u s D n f (mm.read z)

def test (d : Code) (g : Graph) (rounds : Nat) :=
  let mm := menus g (ceilings g rounds).read
  walk mm 137 (finalNode d.label) g.fixed 0 (d.ceiling+d.offset) d.cost (count d.label)

def valid (d : Code) :=
  let g := Front.graph d
  generic g && test d g 4
end Seven.Front

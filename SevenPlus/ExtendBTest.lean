import SevenPlus.EndTest

namespace Seven.ExtendBack
open EndCost

def bill (amount : Nat) (cost height : Int) : Int := if 10 ≤ cost+height then -(amount:Int) else 0

def run (amount : Nat) (g : Graph) (h : Nat → Int) (limit : Int) :
    Nat → Nat → Nat → Int → Int → Int → Bool
  | 0, _, _, n, D, s => decide (s ≤ bill amount n D)
  | k+1, v, u, n, D, s => decide (s ≤ bill amount n D) &&
     [false,true].all fun b =>
       decide (s+g.limit-(if b then g.unit else 0) ≤ -(amount:Int)) ||
       (choices g v b).all fun r =>
         let z := step g h b r
         decide (s+z.top ≤ -(amount:Int) ∨ limit < n+z.cost ∨ 0 < D+z.drift ∨ u &&& z.mask ≠ 0) ||
           run amount g h limit k z.next (u ||| z.mask) (n+z.cost) (D+z.drift) (s+z.cash)

def check (d : EndNames.Code) (k : Nat) :=
  let g := graph d
  generic g && run d.c.score g (ceilings g k).read (137-(d.cost:Int)) 137 (first d.label) g.fixed 0 0 0

end Seven.ExtendBack

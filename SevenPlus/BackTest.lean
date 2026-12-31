import SevenPlus.EndTest

namespace Seven.Back137
open EndCost

def bill (cost height : Int) : Int := if 10 ≤ cost+height then -26000 else 0

def run (g : Graph) (h : Nat → Int) (limit : Int) :
    Nat → Nat → Nat → Int → Int → Int → Bool
  | 0, _, _, n, D, s => decide (s ≤ bill n D)
  | k+1, v, u, n, D, s => decide (s ≤ bill n D) &&
     [false,true].all fun b =>
       decide (s+g.limit-(if b then g.unit else 0) ≤ -26000) ||
       (choices g v b).all fun r =>
         let z := step g h b r
         decide (s+z.top ≤ -26000 ∨ limit < n+z.cost ∨ 0 < D+z.drift ∨ u &&& z.mask ≠ 0) ||
           run g h limit k z.next (u ||| z.mask) (n+z.cost) (D+z.drift) (s+z.cash)

def check (d : EndNames.Code) (k : Nat) :=
  let g := graph d
  generic g && run g (ceilings g k).read (137-(d.cost:Int)) 137 (first d.label) g.fixed 0 0 0

end Seven.Back137

import SevenPlus.EndTest
import ScaleRate
namespace Seven.ScaleBack
open EndCost Scale

def bill (rate : Rate) (cost height low : Int) :=
  -rate.discount ((height+cost)/5) (if 38 ≤ height-low then 1 else 0) cost

def descend (low D : Int) (heavy : Bool) (drift : Int) :=
  min (if heavy then min low (D-26) else low) (D+drift)

def run (rate : Rate) (g : Graph) (h : Nat → Int) (limit : Int) :
    Nat → Nat → Nat → Int → Int → Int → Int → Bool
  | 0, _, _, n, D, low, s => decide (s ≤ bill rate n D low)
  | k+1, v, u, n, D, low, s => decide (s ≤ bill rate n D low) &&
     [false,true].all fun b =>
       decide (s+g.limit-(if b then g.unit else 0) ≤ -(rate.maximum:Int)) ||
       (choices g v b).all fun r =>
         let z := step g h b r
         decide (s+z.top ≤ -(rate.maximum:Int) ∨ limit < n+z.cost ∨ 0 < D+z.drift ∨ u &&& z.mask ≠ 0) ||
           run rate g h limit k z.next (u ||| z.mask) (n+z.cost) (D+z.drift)
             (descend low D b z.drift) (s+z.cash)

def check (d : EndNames.Code) (rate : Rate) (k : Nat) :=
  let g := graph d
  generic g && run rate g (ceilings g k).read (137-(d.cost:Int)) 137 (first d.label) g.fixed 0 0 0 0

end Seven.ScaleBack

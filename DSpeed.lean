import DBands
import DTable
namespace Seven.DTable
open EndNames EndCost

@[always_inline] def charge (unit : Int) (b : Bool) := if b then unit else 0
@[always_inline] def bump (b : Bool) := if b then 2 else 1
@[always_inline] def drift (b : Bool) (q : arc) := 5*(q.width:Int)-26-(if b then 26 else 0)
@[always_inline] def value (unit : Int) (t : Sheet) (q : arc) := charged t q-unit

def validStop (z : Plan d) (n f : Nat) (s D : Int) :=
  decide (s≤z.minimum ∨ n<31 ∨ n+f>137 ∨ D<38+(f:Int) ∨ s≤z.target n D)

def front (t : Sheet) (z : Plan d) (unit cap : Int) :
    Nat → Nat → Nat → Int → Int → Nat → Nat → Bool
  | 0,_,_,s,D,n,f=>validStop z n f s D
  | k+1,v,u,s,D,n,f=> validStop z n f s D &&
      [false,true].all fun b =>
        let a := s-charge unit b
        decide (a+cap ≤ z.minimum ∨ (b=true ∧ D≤26)) ||
        (Tight.read (catalog true b) v).all fun q =>
          let y := D+drift b q
          let cash := a+value unit t q
          let m := n+bump b
          let r := f+(q.width==5).toNat
          decide (y ≤ 0 ∨ cash + cap ≤ z.minimum ∨ u &&& q.mask ≠ 0) ||
            !Front.good m r y || front t z unit cap k q.next (u ||| q.mask) cash y m r

def back (t : Sheet) (z : Plan d) (unit cap limit : Int) :
    Nat → Nat → Nat → Int → Int → Int → Int → Bool
  | 0,_,_,n,D,low,s=>decide (s ≤ z.bill n D low)
  | k+1,v,u,n,D,low,s=>decide (s ≤ z.bill n D low) &&
     [false,true].all fun b =>
       let a := s-charge unit b
       let m := n+(bump b:Int)
       let h := -(z.rate.maximum:Int)
       decide (a+cap ≤ h ∨ limit<m) ||
       (Tight.read (catalog false b) v).all fun q =>
         let y := D+drift b q
         let cash := a+value unit t q
         decide (0 < y ∨ cash + cap ≤ h ∨ u &&& q.mask ≠ 0) ||
          back t z unit cap limit k q.next (u ||| q.mask) m y
           (ScaleBack.descend low D b (drift b q)) cash

def testFront (d : Code) (t : Sheet) (z : Plan d) :=
  front t z d.c.unit d.c.cap 137 (Front.finalNode d.label)
   (Tight.fixed d.label) 0 (d.ceiling+d.offset) d.cost (count d.label)
def testBack (d : Code) (t : Sheet) (z : Plan d) :=
  back t z d.c.unit d.c.cap (137-(d.cost:Int)) 137 (first d.label) (Tight.fixed d.label) 0 0 0 0

def test (d : Code) (z : Plan d) :=
  let t := Tight.dues d
  testFront d t z && testBack d t z

end Seven.DTable

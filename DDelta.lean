import DSpeed
namespace Seven.DDelta
open DTable EndNames EndCost
def front (t : Sheet) (z : Plan d) (unit cap : Int) :
    Nat → Nat → Nat → Int → Int → Nat → Nat → Bool
  | 0,_,_,s,D,n,f=>validStop z n f s D
  | k+1,v,u,s,D,n,f=> validStop z n f s D &&
      [false,true].all fun b =>
        let a := s-DTable.charge unit b
        decide (a+cap ≤ z.minimum ∨ (b=true ∧ D≤26)) ||
        let balance := a-unit
        let least := (1+z.minimum-cap-balance).toNat
        (Tight.read (catalog true b) v).all fun q =>
          let amount := (Tight.read t q.idx).read q.width
          decide (amount < least) ||
          decide (u &&& q.mask ≠ 0) ||
          let y := D+DTable.drift b q
          let cash := balance + (amount:Int)
          let m := n+bump b
          let r := f+(q.width==5).toNat
          decide (y ≤ 0) ||
            !Front.good m r y || front t z unit cap k q.next (u ||| q.mask) cash y m r

def back (t : Sheet) (z : Plan d) (unit cap limit : Int) :
    Nat → Nat → Nat → Int → Int → Int → Int → Bool
  | 0,_,_,n,D,low,s=>decide (s ≤ z.bill n D low)
  | k+1,v,u,n,D,low,s=>decide (s ≤ z.bill n D low) &&
     [false,true].all fun b =>
       let a := s-DTable.charge unit b
       let m := n+(bump b:Int)
       let h := -(z.rate.maximum:Int)
       decide (a+cap ≤ h ∨ limit<m) ||
       let balance := a-unit
       let least := (1+h-cap-balance).toNat
       (Tight.read (catalog false b) v).all fun q =>
         let amount := (Tight.read t q.idx).read q.width
         decide (amount < least) ||
         decide (u &&& q.mask ≠ 0) ||
         let y := D+DTable.drift b q
         let cash := balance + (amount:Int)
         decide (0 < y) ||
          back t z unit cap limit k q.next (u ||| q.mask) m y
           (ScaleBack.descend low D b (DTable.drift b q)) cash

def testFront (d : Code) (t : Sheet) (z : Plan d) :=
  front t z d.c.unit d.c.cap 137 (Front.finalNode d.label)
   (Tight.fixed d.label) 0 (d.ceiling+d.offset) d.cost (count d.label)
def testBack (d : Code) (t : Sheet) (z : Plan d) :=
  back t z d.c.unit d.c.cap (137-(d.cost:Int)) 137 (first d.label) (Tight.fixed d.label) 0 0 0 0

def test (d : Code) (z : Plan d) :=
  let t := Tight.dues d
  testFront d t z && testBack d t z

end Seven.DDelta

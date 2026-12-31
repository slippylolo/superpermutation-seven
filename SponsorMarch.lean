import SponsorFleet
import MarchFast
namespace Seven.SponsorMarch
open EndNames

def run (d : Code) (t : Fleet.Book) (v : Nat) (u : Fleet.Board) (s D : Int) (n f : Nat) :=
 if d.c.excess=0 ∧ 0≤D then
   MarchFast.walk t d.c.score 137 v u (s+t.cap-d.x).toNat D.toNat n f
 else Fleet.walk t (DTable.simple d d.c.score) 137 v u s D n f

def test (d : Code) (t : Turbo.Book) (rs : Pattern) (u : Turbo.Board) : Bool :=
  let k := d.label.length
  decide (rs.take k=d.label) &&
  match SponsorFleet.value t (rs.drop k) with
  | none => false
  | some v =>
    let cost := weight rs
    let s := v - (d.c.unit:Int)*((cost:Int)-d.cost)
    !(run d ⟨t,d.c.unit,d.c.cap⟩ (Front.finalNode rs) u s (height rs) cost (EndCost.count rs))[1024]
end Seven.SponsorMarch

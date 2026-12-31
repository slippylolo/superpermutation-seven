import Fleet
import Patron
namespace Seven.SponsorFleet
open EndNames

def value (t : @& Turbo.Book) : Pattern → Option Int
  | [] => some 0
  | r::rs =>
    let i := EndCost.number r
    if h : i/6<5040 then
      let p := t.dues[i/6]
      if p.f.toNat≥1000000 then none else
      (value t rs).map fun x => (Fleet.cash p (i%6+1):Int)+x
    else none

def test (d : Code) (t : Turbo.Book) (rs : Pattern) (u : Turbo.Board) : Bool :=
  let k := d.label.length
  decide (rs.take k=d.label) &&
  match value t (rs.drop k) with
  | none => false
  | some v =>
    let cost := weight rs
    let s := v - (d.c.unit:Int)*((cost:Int)-d.cost)
    let z := DTable.simple d d.c.score
    !(Fleet.walk ⟨t,d.c.unit,d.c.cap⟩ z 137 (Front.finalNode rs) u
        s (height rs) cost (EndCost.count rs))[1024]
end Seven.SponsorFleet

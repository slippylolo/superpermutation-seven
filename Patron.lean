import Stride
namespace Seven.Patron
open EndNames

def value (t : Tile.Book) : Pattern → Int
  | [] => 0
  | r::rs =>
    let i := EndCost.number r
    ((Tight.read t.dues (i/6)).paid.read (i%6+1):Int) + value t rs

def test (d : Code) (t : Tile.Book) (rows : Pattern) : Bool :=
  let k := d.label.length
  decide (rows.take k=d.label) &&
  let cost := weight rows
  let s := value t (rows.drop k) - (d.c.unit:Int)*((cost:Int)-d.cost)
  let z := DTable.simple d d.c.score
  !(Stride.walk t z 137 (Front.finalNode rows) (Tile.start {d with label:=rows})
    s (height rows) cost (EndCost.count rows))[1024]
end Seven.Patron

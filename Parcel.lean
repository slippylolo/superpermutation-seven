import Sheet
import PageSpecial
namespace Seven.Forest.Fare
structure Part where
  lo : Nat
  hi : Nat
  labels : Bool
  header : String
  data : String

def pay (a : Part) := sheet (if a.labels then Page.special else []) a.lo a.hi a.header a.data

def paid (ps : List Part) :=
  (ps.map (fun a => Task.spawn (fun _ => pay a))).all (fun t => t.get)
end Seven.Forest.Fare

import SevenPlus.WholeMap
import SevenPlus.PriceText

namespace Seven.Tables
open WholeGate

def point : List String → Nat × Witness
  | [mask,p,r,m,a] => (decimal mask, ⟨decimal p, r=="1", decimal m, decimal a⟩)
  | _ => default

def makeMap (text : String) : Std.HashMap Nat Witness :=
  (text.splitOn "\n").foldl (fun a row =>
    let (n,w) := point (row.splitOn " ")
    a.insert n w) {}

end Seven.Tables

import ForestKeys
import ForestData

namespace Seven.Forest
open Beginnings Scopes

def bins (_load : Unit := ()) := packed.map (fun t=>(t.splitOn ".").toArray)

def restore (data : ByteArray) : Nat → Nat → Start → Start
  | 0,_,a => a
  | n+1,j,a =>
    match read data j >>= child a.2 with
    | none => ([],[])
    | some r => restore data n (j+2) (r::a.1,finalVisit r)

def table (i : Nat) : Start :=
  let t := ((bins[i/256]?.getD #[])[i%256]?).getD ""
  restore t.toUTF8 19 0 ([fixed],finalVisit fixed)

end Seven.Forest

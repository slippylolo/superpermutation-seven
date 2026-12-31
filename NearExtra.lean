import SevenPlus.ParallelLists
import NearOffer
import SevenPlus.ABounds
namespace Seven.NearTri
def extra (c : WholeGate.Code) :=
  if c.pieces ∈ special then
    match Lead.records[c.pieces]? with
    | none => false
    | some r => rerun c r
  else true
theorem extras : Tables.allPaths.all extra=true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.NearTri

import SevenPlus.ParallelLists
import TriCheck
import SevenPlus.ABounds
namespace Seven.LowTri
def skipA : Cases := [(11, 8)]
def skipAtA (c : WholeGate.Code) := if c.pieces ∈ [5820, 6239] then skipA else []
def screenA (c : WholeGate.Code) := screenWith (skipAtA c) (choice [] []) c
theorem paidA : Tables.tableA.all screenA = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.LowTri

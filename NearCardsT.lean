import SevenPlus.ParallelLists
import TriCheck
import SevenPlus.ABounds
namespace Seven.LowTri
def skipAtT (c : WholeGate.Code) : Cases :=
  if c.pieces = 15011 then [(11,8)] else if c.pieces = 15014 then [(14,3)] else []
def nearT (c : WholeGate.Code) := screenWith (skipAtT c) (choice [] []) c
theorem paidNearT : Tables.tableT.all nearT = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.LowTri

import SevenPlus.ParallelLists
import TriCheck
import SevenPlus.PBounds
namespace Seven.LowTri
def skipP : Cases := []
def screenP := screenWith skipP (choice [] [])
theorem paidP : Tables.tableP.all screenP = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.LowTri

import SevenPlus.ParallelLists
import HighCheck
import PeakSwapData
import HighScan
import SevenPlus.ABounds
namespace Seven.LowHigh
def qualifies (d : WholeGate.Code) :=
  d.payable && screen d 0 &&
  match Lead.records[d.pieces]? with
  | none => false
  | some r => decide (d.excess=0 ∧ d.mask=r.mask ∧ d.rows=r.size) && LongScan.highValid d r

def represented (c : WholeGate.Code) :=
  decide (allowance c.pieces=0) || reserve.any (fun d=>d.pieces==c.pieces)

theorem reserves : reserve.all qualifies=true := by
  apply Seven.Tables.checkedLists
  native_decide
theorem representation : Tables.allPaths.all represented=true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.LowHigh

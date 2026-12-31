import SixCap
import FewTarget
import SpecialFew
import SevenPlus.WBounds
namespace Seven.Cost137.Few
open WholeGate
def accept (k : Nat) (d : Code) :=
  !d.mixed || fits k d || alternatives.any (fun p => Six.alike d p && fits k p)

theorem accepted : Tables.tableW.all (accept 2) = true ∧
    Tables.tableW.all (accept 3) = true := by native_decide
end Seven.Cost137.Few

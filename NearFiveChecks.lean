import NearFiveScan
import SevenPlus.MoveIndex

namespace Seven.NearFive
open Losses137
def t := uniform 8 43 43

theorem scanned : (firstIncluded (ZeroLoss.stored t) && scan (ZeroLoss.stored t) 128 0 0 5 0) = true := by native_decide

def shape (n : Nat) := n ≤ 66 ∧ (3*(n+1))%8 ≠ 2
instance (n : Nat) : Decidable (shape n) := by unfold shape;infer_instance
theorem widths : patterns.all (fun a => decide (shape a.1)) = true := by decide +kernel

end Seven.NearFive

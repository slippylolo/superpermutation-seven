import MediumOwn
import EscapePrice
import SevenPlus.SprintSound

namespace Seven.PositiveBridge
open WholeGate

def ownTest (c : Code) := Sprint.payable c &&
  decide (c.excess=0 ∧ c.mask.testBit 720 = false ∧ (c.unit:Int)*(137-(c.rows:Int))+c.cap < c.total)
theorem paidOwn : mediumOwn.all ownTest = true := by native_decide

theorem goodOwn (c : Code) (h : c ∈ mediumOwn) : Escape.ownOK c := by
  obtain ⟨paid,other⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp paidOwn c h)
  exact ⟨Sprint.sound c paid,of_decide_eq_true other⟩
end Seven.PositiveBridge

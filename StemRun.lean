import StemData
namespace Seven.PositiveBridge.High
set_option maxHeartbeats 0 in
theorem stemsCheck : checkStems stems = true ∧ stems.size = 9694 := by native_decide
end Seven.PositiveBridge.High

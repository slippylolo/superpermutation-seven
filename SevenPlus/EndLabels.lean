import SevenPlus.EndForest
import SevenPlus.EndTable
namespace Seven.EndNames
theorem labelsCovered : cover 30 allEnds = true := by
  apply divided_ok
  native_decide
end Seven.EndNames

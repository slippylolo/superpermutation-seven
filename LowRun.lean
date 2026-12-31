import ZipShort
import LowData
namespace Seven.PositiveBridge.High
set_option maxHeartbeats 0 in
theorem checkedLow : lowTest lowCards = true :=
  Zip.fromSteady (show Zip.steadyLow lowCards from by native_decide)
end Seven.PositiveBridge.High

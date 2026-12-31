import ZipFunds
import HighData
namespace Seven.PositiveBridge.High
set_option maxHeartbeats 0 in
theorem checked : (covered 43 8 (book cards) && cards.all good) = true :=
  Zip.high_ok (show Zip.high cards from by native_decide)
end Seven.PositiveBridge.High

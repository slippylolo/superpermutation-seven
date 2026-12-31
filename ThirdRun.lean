import ZipAdvanced
import MeanData
import PeakData
namespace Seven.PositiveBridge.High
set_option maxHeartbeats 0 in
theorem thirdPass : stretch 2161 405 135 (peakCards++meanCards) = true :=
  Zip.fromLong (show Zip.wideLong 2161 405 135 (peakCards++meanCards) from by native_decide)
end Seven.PositiveBridge.High

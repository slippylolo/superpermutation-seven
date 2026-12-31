import ZipReady
import NarrowData
namespace Seven.PositiveBridge.High
set_option maxHeartbeats 0 in
theorem narrowPass : narrowTest narrowCards = true :=
  Zip.slim_ok (show Zip.long 163 31 31 narrowCards from by native_decide)
end Seven.PositiveBridge.High

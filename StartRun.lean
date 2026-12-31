import ZipReady
import StartData
namespace Seven.PositiveBridge.High
set_option maxHeartbeats 0 in
theorem startPass : testStarts startCards = true :=
  Zip.first_ok (show Zip.batch 157 30 30 (fun p=> !matching p || book startCards p) startCards from by native_decide)
end Seven.PositiveBridge.High

import FluxKeys
import FluxData0
import FluxData1
import FluxData2
import FluxData3
import FluxData4
import FluxData5
namespace Seven.PositiveBridge.High.Flux
def offers := prices0 ++ prices1 ++ prices2 ++ prices3 ++ prices4 ++ prices5
theorem paid : certify collection offers = true ∧ collection.length = 5638 := by native_decide
end Seven.PositiveBridge.High.Flux

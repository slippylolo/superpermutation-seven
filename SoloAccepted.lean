import SoloPrices
import SoloTable
namespace Seven.SoloLoss
theorem checkedPrices : zeros.all (fun p => checkPrice (price data p)) = true := by native_decide
end Seven.SoloLoss

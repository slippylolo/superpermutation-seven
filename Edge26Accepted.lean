import SevenPlus.ParallelLists
import Edge26Extra
import Edge26Table
namespace Seven.Edge26Loss
def special := ("01234566 12340566 23401566 34012564 53402166 34025166 40253166 02534164 10254366 02541366 25410366 54102363 23540163".splitOn " ").map tok
theorem checkedPrices : orbits.all (fun p => decide (p = special ∧ p.length=13) || checkPrice (price data p)) = true := by
  apply Seven.Tables.checkedLists
  native_decide
end Seven.Edge26Loss

import SevenPlus.ParallelLists
import SevenPlus.ExtendResult
import SevenPlus.ExtendWitness
import SevenPlus.ExtendPrices
namespace Seven.Extend
open Reflection Beginnings.Scopes
theorem checked : prices.all check=true := by
  apply Seven.Tables.checkedLists
  native_decide
theorem complete : supplied prices=true := by native_decide
theorem extensions (ends : LongEnds) :
    ∀ c ∈ obligations Beginnings.retained job, c.kind=.extend → PaysSmall c :=
  cover ends prices checked witness complete
end Seven.Extend

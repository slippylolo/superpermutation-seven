import SevenPlus.StopResult
import SevenPlus.Stop0
import SevenPlus.Stop1
import SevenPlus.Stop2
import SevenPlus.Stop3

namespace Seven.StopGate
open Beginnings.Scopes Reflection

def prices := Stop0 ++ Stop1 ++ Stop2 ++ Stop3

theorem tested : prices.all check = true := by
  simp only [prices,List.all_append,Stop0_ok,Stop1_ok,Stop2_ok,Stop3_ok,Bool.true_and]

theorem labelsPresent : supplied prices = true := by native_decide

theorem stops : ∀ a ∈ obligations Beginnings.retained job, a.kind = .stop → PaysSmall a :=
  result prices tested labelsPresent

end Seven.StopGate

import SevenPlus.EndUnit
import SevenPlus.EndTrace
import SevenPlus.EndResult

namespace Seven.EndNames

theorem combine (xs ys : List Code)
    (x : xs.all checked = true) (y : ys.all checked = true) :
    (xs++ys).all checked = true := by
  simp only [List.all_append, x, y, Bool.true_and]

theorem allShort (ds : List Code) (labels : cover 30 ds = true)
    (paid : ds.all checked = true) : Reflection.ShortPrices := by
  have ok : ∀ d ∈ ds, gate d = true ∧ EndCost.valid d = true := by
    intro d mem
    simpa only [checked,Bool.and_eq_true] using List.all_eq_true.mp paid d mem
  apply shortPrices ds labels
  · exact List.all_eq_true.mpr (fun d hd => (ok d hd).1)
  · exact fun d hd => EndCost.valid_ok d (ok d hd).2

end Seven.EndNames

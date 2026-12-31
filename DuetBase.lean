import SevenPlus.ParallelLists
import DuetBook
namespace Seven.PositiveBridge.Second
theorem basicPrices : covers x.groups book = true ∧
    book.all (tests quick x.groups decoder) = true := by
  have both : Tables.parallelLists (List.range x.groups.size) (fun i => book.any (includes i)) = true ∧
      Tables.parallelLists book (tests quick x.groups decoder) = true := by native_decide
  exact ⟨Tables.checkedLists _ _ both.1, Tables.checkedLists _ _ both.2⟩
theorem paidIfPaths (ok : book.all (tests f x.groups decoder) = true)
    (sound : ∀ d, f d = true → ArmAndRoute d) : PaidGroups x.groups :=
  combineChecked basicPrices.1 basicPrices.2 ok sound
end Seven.PositiveBridge.Second

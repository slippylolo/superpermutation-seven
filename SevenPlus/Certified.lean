import SevenPlus.PairSearch
import SevenPlus.ParallelLists
namespace Seven.Pairs

theorem distributed_ok (bs : List Nat)
    (ok : Tables.parallelLists bs (fun b => testAll [b]) = true) : testAll bs = true := by
  have h := Tables.checkedLists _ _ ok
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨b,hb,m⟩ := List.mem_flatMap.mp hp
  have one := List.all_eq_true.mp h b hb
  exact List.all_eq_true.mp one p (List.mem_flatMap.mpr ⟨b,by simp,m⟩)

theorem successful : testAll active = true := by
  apply distributed_ok
  native_decide

end Seven.Pairs

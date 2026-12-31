import ThirdBook
import SevenPlus.CheckedA
namespace Seven.Except
def Normal := ∀ c ∈ Tables.allPaths, ∃ h ts, trial ts c h=true ∧
  ∀ x∈ts, ∀ r, Lead.records[x.index]?=some r → ∃ d, rescue x d r=true
def PairsOK := ∀ c ∈ Tables.allPaths, swapTest c 0=true ∨
  ∃ x : Third, x.index=c.pieces ∧ x.correct=true

theorem fromOriginal (ok : Tables.allPaths.all (original ids)=true) (good : GoodList ids) : PairsOK := by
  intro c m
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok c m) with inside|cheap
  · exact .inr (good _ (List.contains_iff_mem.mp inside))
  · exact .inl cheap

end Seven.Except

import ThirdFast
import BatchRatesOK
import BranchRearOK
import PathBellProof

namespace Seven.LongScan
attribute [local irreducible] Bell.tolls Bell.ranges
theorem goAhead_ok : Joint.sound goAhead := by
  intro c q one two best steps b f hb hf active ok
  simp only [swapRun,active,↓reduceIte]
  simp only [goAhead,Bell.fastTolls_eq] at ok
  obtain ⟨tested,walk⟩ := Bool.and_eq_true_iff.mp ok
  exact Bell.runOK c tested (by
    intro u s d n _ pass
    exact rear_ok c q one two best hb pass)
    (Bell.upperF c steps) (by omega) walk
end Seven.LongScan

namespace Seven.Except
theorem Third.fast_ok (h : Third.fast x=true) : x.correct=true := by
  unfold Third.fast at h
  unfold Third.correct
  cases e : Lead.records[x.index]? with
  | none => simp [e] at h
  | some r =>
    simp only [e,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    refine ⟨h.1,?_⟩
    rcases h.2 with yes|yes
    · exact LongScan.jointValid_ok LongScan.goAhead_ok yes
    · exact yes
end Seven.Except

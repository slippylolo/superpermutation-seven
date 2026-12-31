import LowScanFusion
import LowStem
import SevenPlus.PathTest
namespace Seven.Except.Low
open Tables WholeGate

def bothTests := whichPath (fun c r => LongScan.dualValid c r profile)

theorem bothTests_eq (c : Code) : bothTests c = (paths c && screen c) := by
  unfold bothTests paths screen whichPath test
  cases e : Lead.records[c.pieces]? with
  | none => rfl
  | some r =>
    dsimp only
    rw [LongScan.dualValid_eq (v:=profile) rfl rfl]
    cases decide (c.excess=0 ∧ c.rows=r.size ∧ c.mask=r.mask) <;> simp only [Bool.true_and,Bool.false_and]

theorem both_ok (cs : List Code) (ok : cs.all bothTests = true) :
    cs.all paths = true ∧ cs.all screen = true := by
  simp only [List.all_eq_true,bothTests_eq,Bool.and_eq_true] at ok
  exact ⟨List.all_eq_true.mpr (fun c hc => (ok c hc).1),
    List.all_eq_true.mpr (fun c hc => (ok c hc).2)⟩
end Seven.Except.Low

import PathMirrorProof
import LowRosterDual
namespace Seven.Except.Low
open Tables WholeGate
theorem fusedCard_ok (c : Code) (ok : whichPath SwiftArms.fused c = true) : bothTests c = true := by
  unfold bothTests whichPath at *
  cases h : Lead.records[c.pieces]? with
  | none => simp [h] at ok
  | some r =>
    simp only [h,Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1,SwiftArms.fused_ok c r ok.2⟩

def quickTwin (c : Code) (r : Lead.Record) := Bell.twinMatch c r 2

theorem quickTwin_ok (c : Code) (ok : whichPath quickTwin c = true) : bothTests c = true := by
  unfold bothTests whichPath at *
  cases h : Lead.records[c.pieces]? with
  | none => simp [h] at ok
  | some r =>
    simp only [h,Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1,Bell.twinMatch_ok c r ok.2⟩

def swiftBoth (c : Code) :=
  whichPath quickTwin c || (whichPath SwiftArms.fused c || bothTests c)
def swiftFix (f : Fix) (c : Code) :=
  if (f c.pieces).isNone then swiftBoth c else paths c && solve f c

theorem swiftBoth_eq (c : Code) : swiftBoth c = bothTests c := by
  unfold swiftBoth
  cases yes : whichPath quickTwin c
  · cases e : whichPath SwiftArms.fused c
    · simp
    · simp [fusedCard_ok c e]
  · simp [quickTwin_ok c yes]
theorem swiftFix_eq (f : Fix) (c : Code) : swiftFix f c = joint f c := by
  simp only [swiftFix,joint,swiftBoth_eq]

def quickRun (cs : List Code) (_ : Unit) := parallelLists cs swiftBoth
def quickFixRun (cs : List Code) (f : Fix) (_ : Unit) := parallelLists cs (swiftFix f)

theorem quick_ok (ok : quickRun cs () = true) : cs.all paths = true ∧ cs.all screen = true := by
  apply parallel_ok
  unfold quickRun at ok
  rw [funext swiftBoth_eq] at ok
  exact ok

theorem quickFix_ok (ok : quickFixRun cs f () = true) : cs.all paths = true ∧ cs.all (solve f) = true := by
  apply parallelFix_ok
  unfold quickFixRun at ok
  rw [funext (swiftFix_eq f)] at ok
  exact ok
end Seven.Except.Low

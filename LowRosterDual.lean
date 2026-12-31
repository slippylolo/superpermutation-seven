import LowRoster
import LowScanPack
import SevenPlus.ParallelLists
namespace Seven.Except.Low
open Tables WholeGate

def joint (f : Fix) (c : Code) :=
  if (f c.pieces).isNone then bothTests c else paths c && solve f c

theorem joint_eq (f : Fix) (c : Code) : joint f c = (paths c && solve f c) := by
  cases e : f c.pieces with
  | none => simp [joint,e,solve,bothTests_eq]
  | some v => simp [joint,e]

def jointRun (cs : List Code) (f : Fix) (_ : Unit) := parallelLists cs (joint f)
def bothRun (cs : List Code) (_ : Unit) := parallelLists cs bothTests

theorem parallel_ok (ok : bothRun cs () = true) : cs.all paths = true ∧ cs.all screen = true :=
  both_ok cs (checkedLists cs bothTests ok)

theorem parallelFix_ok (ok : jointRun cs f () = true) : cs.all paths = true ∧ cs.all (solve f) = true := by
  have h := checkedLists cs (joint f) ok
  simp only [List.all_eq_true,joint_eq,Bool.and_eq_true] at h
  exact ⟨List.all_eq_true.mpr (fun c hc => (h c hc).1),
    List.all_eq_true.mpr (fun c hc => (h c hc).2)⟩
end Seven.Except.Low

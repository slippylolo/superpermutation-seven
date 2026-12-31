import FerrisProof
import FerrisList
import SevenPlus.SprintSound
namespace Seven.PositiveBridge.Ferris
open WholeGate
def Scored (c : Code) := ∀ a, c.fixed a → c.payable = true →
  guards a (Dense.price c.p) c.unit ((c.cap:Int)-c.unit+1)
def AllScored (cs : List Code) := ∀ c ∈ cs, Scored c
theorem markAll (own cs : List Code) (h : testList own cs = true) : AllScored cs := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have good : ∀ k ∈ own, Escape.ownOK k := by
    intro k mem
    obtain ⟨paid,rest⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp a k mem)
    exact ⟨Sprint.sound k paid,of_decide_eq_true rest⟩
  intro c mem support key pay
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp b c mem) with fast | slow
  · exact checked c support key pay own good fast
  · exact checked c support key pay own good slow
theorem both (xs ys : List Code) (hx : AllScored xs) (hy : AllScored ys) : AllScored (xs++ys) := by
  intro c mem
  exact (List.mem_append.mp mem).elim (hx c) (hy c)
end Seven.PositiveBridge.Ferris

import SevenPlus.SprintSound
import SevenPlus.PaidTest
import SevenPlus.Sections

namespace Seven.Tables
open WholeGate

theorem paid (cs : List Code) (h : cs.all economic = true) :
    cs.all Code.payable = true := by
  apply List.all_eq_true.mpr
  intro c mem
  exact Sprint.sound c (List.all_eq_true.mp h c mem)

theorem fullyPaid (cs : List Code) (h : cs.all whole = true) :
    cs.all Code.valid = true := by
  apply List.all_eq_true.mpr
  intro c mem
  have yes := List.all_eq_true.mp h c mem
  simp only [whole, Bool.and_eq_true] at yes
  simp only [Code.valid, Bool.and_eq_true]
  exact ⟨yes.1,Sprint.sound c yes.2⟩

end Seven.Tables

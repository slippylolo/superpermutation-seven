import SevenPlus.SoleData
import SevenPlus.SprintSound
import SevenPlus.ParallelLists
namespace Seven.Sole

def liftCard (c : Card) : WholeGate.Code :=
  ⟨0,0,0,mask c.rows,false,false,100000,c.maximum,c.maximum,c.prices⟩

def probe (c : Card) :=
  decide (13600000 + c.maximum < ((List.range 720).map c.p).sum + 100000*(c.rows.length+1)) &&
  Ridge.payable (liftCard c)

theorem probe_ok (c : Card) (h : probe c = true) : valid c = true := by
  obtain ⟨ineq,pay⟩ := Bool.and_eq_true_iff.mp h
  have p := Ridge.sound (liftCard c) pay
  simp only [WholeGate.Code.payable,Bool.and_eq_true] at p
  simp only [valid,Bool.and_eq_true]
  exact ⟨⟨⟨p.1.1.1,ineq⟩,p.1.1.2⟩,p.2⟩

theorem probes_ok (ok : Tables.parallelLists cards probe = true) : cards.all valid = true :=
  List.all_eq_true.mpr (fun c hit => probe_ok c (List.all_eq_true.mp (Tables.checkedLists _ _ ok) c hit))
theorem fourValidated : cards.all valid = true := by
  apply probes_ok
  native_decide
end Seven.Sole

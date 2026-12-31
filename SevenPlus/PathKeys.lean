import SevenPlus.PriceText
import SevenPlus.LeadChecked

namespace Seven.Tables
open WholeGate Lead

def whichPath (test : Code → Record → Bool) (c : Code) :=
  match records[c.pieces]? with
  | none => false
  | some r =>
    decide (c.excess = 0 ∧ c.rows = r.size ∧ c.mask = r.mask) && test c r

theorem pathFromTable (cs : List Code)
    (all : cs.all Code.payable = true) (test : Code → Record → Bool)
    (ok : cs.all (whichPath test) = true)
    (eq : cs.map Code.pieces = List.range records.size)
    {i : Nat} {r : Record} (find : records[i]? = some r) :
    ∃ c, c.payable = true ∧ c.excess = 0 ∧ c.rows = r.size ∧
      c.mask = r.mask ∧ test c r = true := by
  have small : i < records.size := by
    by_cases yes : i < records.size
    · exact yes
    · simp [yes] at find
  have mem : i ∈ cs.map Code.pieces := eq ▸ (List.mem_range.mpr small)
  obtain ⟨c,mc,idx⟩ := List.mem_map.mp mem
  have yes := List.all_eq_true.mp ok c mc
  simp only [whichPath,idx,find,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact ⟨c,List.all_eq_true.mp all c mc,yes.1.1,yes.1.2.1,yes.1.2.2,yes.2⟩

end Seven.Tables

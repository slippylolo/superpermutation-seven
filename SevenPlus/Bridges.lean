import SevenPlus.Sections
import SevenPlus.BridgeAll
import SevenPlus.PairCoverage

namespace Seven.Tables
open WholeGate

theorem bothOK (cs : List Code)
    (all : cs.all Code.payable = true)
    (pass : cs.all (fun c => BridgePrice.gate (Pairs.decode c.score) c c.mixed) = true)
    (eq : cs.map Code.score = Pairs.approved) : Cuts.Early.Interval.BridgeTests := by
  apply BridgePrice.bridges Pairs.tipSuccess Pairs.successful
  intro i h
  rw [←eq, List.mem_map] at h
  obtain ⟨c,mc,rfl⟩ := h
  exact ⟨c,c.mixed,List.all_eq_true.mp all c mc,List.all_eq_true.mp pass c mc⟩

end Seven.Tables

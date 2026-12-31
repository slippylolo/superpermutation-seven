import SevenPlus.StopGate
import SevenPlus.StopWitness

namespace Seven.StopGate
open ClassTree Prefix Reflection EndNames Beginnings.Scopes

def supplied (ds : List EndNames.Code) :=
  let names := ds.map EndNames.Code.label
  rows.all fun r => names.contains r

theorem result (ds : List EndNames.Code) (ok : ds.all check = true) (cov : supplied ds = true) :
    ∀ a ∈ obligations Beginnings.retained job, a.kind = .stop → PaysSmall a := by
  intro a mem kind q rs b h _ f inj sm fit
  have label := StopScan.covered_ok witness a mem kind
  have m := List.all_eq_true.mp cov a.rows label
  obtain ⟨d,hd,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp m)
  have same : a.rows = (terminal rs).map (token f) := by
    simpa [kind] using fit.2
  exact (excluded d (List.all_eq_true.mp ok _ hd) h f inj sm (he.trans same).symm).elim

end Seven.StopGate

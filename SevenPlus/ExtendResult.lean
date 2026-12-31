import SevenPlus.ExtendRows
import SevenPlus.ExtendCheck
namespace Seven.Extend
open Reflection EndNames Beginnings.Scopes

def supplied (ds : List Code) :=
  let labels := ds.map Code.label
  rows.all fun r => !r.isEmpty && labels.contains r

theorem cover (ends : LongEnds) (ds : List Code) (records : ds.all check=true)
    (seen : ExtendScan.covered rows=true) (ok : supplied ds=true) :
    ∀ c ∈ obligations Beginnings.retained job, c.kind=.extend → PaysSmall c := by
  intro c mem kind
  have hh := ExtendScan.covered_ok seen c mem kind
  obtain ⟨ne,has⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok c.rows hh)
  obtain ⟨d,hd,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp has)
  have non : d.label ≠ [] := by intro e; simp [←eq,e] at ne
  exact check_ok ends c d kind eq.symm non (List.all_eq_true.mp records d hd)
end Seven.Extend

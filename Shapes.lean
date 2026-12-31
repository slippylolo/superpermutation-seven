import Tight
namespace Seven.Tight
open EndNames EndCost

theorem rd (m : Memo α) (z : Nat) : read m z = m.read z := rfl

theorem table_props (d : Code) (z : Nat) :
    let r := (Front.graph d).rows.read z
    r.next = (arc z).next ∧ r.mask = (arc z).mask ∧
    r.value = (((LongScan.table d.c false).get (z/6) (z%6+1)).pay:Int) - d.c.unit := by
  simp only [Front.graph,build_eq,Front.item,EndCost.item,LongScan.prepared_eq,
    arc,occupiedBy,rawMask,Sole.read_eq,raw,LongScan.table,LongScan.info]
  simp

theorem fixed_eq (d : Code) : (Front.graph d).fixed = fixed d.label := by
  have aux (a : Pattern) : used (Front.graph d).rows a = fixed a := by
    induction a with
    | nil => rfl
    | cons r rs ih => simp only [used,fixed,arcs,build_eq,(table_props d _).2.1,ih]
  exact aux _

theorem choices_ok (d : Code) (v : Nat) (m : r ∈ EndCost.choices (Front.graph d) v false) :
    ∃ z ∈ Front.light.read v,(Front.graph d).rows.read z = r := by
  change r ∈ (Front.offers (Front.graph d).rows (Front.graph d).fixed false).read v at m
  simp only [Front.offers,build_eq,Front.geometry,Bool.false_eq_true,↓reduceIte,List.mem_filterMap] at m
  obtain ⟨z,mem,h⟩ := m
  split at h
  · exact ⟨z,mem,Option.some.inj h⟩
  · cases h

theorem dues_eq (d : Code) (v k : Nat) (lo : 1 ≤ k) (hi : k ≤ 6) :
    (read (dues d) v).read k = ((LongScan.table d.c false).get v k).pay := by
  simp only [dues,rd,build_eq,amounts,vectors,vector,LongScan.forwardClasses,LongScan.cache_eq,
     LongScan.table,LongScan.info,←LongScan.payments_eq]
  have hh : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Six.read,LongScan.payments,Nat.add_assoc]

end Seven.Tight

import SevenPlus.PriceText

namespace Seven.Tables
open WholeGate

theorem allBoth (v : Code → Bool) (xs ys : List Code)
    (x : xs.all v = true) (y : ys.all v = true) : (xs++ys).all v = true := by
  simp only [List.all_append, x, y, Bool.true_and]

theorem lookup (cs : List Code) (v : Code → Bool) (ok : cs.all v = true)
    {i : Nat} {c : Code} (atIndex : cs.toArray[i]? = some c) : v c = true := by
  have eq : cs[i]? = some c := by simpa using atIndex
  exact List.all_eq_true.mp ok c (List.mem_of_getElem? eq)

theorem byValue (cs : List Code) (v : Code → Bool) (ok : cs.all v = true)
    (n : Nat) (mem : n ∈ cs.map Code.score) : ∃ c, c.score = n ∧ v c = true := by
  obtain ⟨c,mc,eq⟩ := List.mem_map.mp mem
  exact ⟨c,eq,List.all_eq_true.mp ok c mc⟩

end Seven.Tables

import PagesRunDirect00





namespace Seven.Direct
open EndNames Reflection Beginnings.Scopes

def sample250 := cards0 ++ cards1 ++ cards2 ++ cards3 ++ cards4
def labels := sample250.map Code.label

theorem ok250 : sample250.all check = true := by
  simp only [sample250,List.all_append,answers0,answers1,answers2,answers3,answers4,Bool.true_and]

theorem size : labels.length=250 ∧ labels.Nodup ∧ [] ∉ labels := by native_decide

theorem accepted (ends : LongEnds) (a : Scope) (hit : a.rows ∈ labels) : PaysSmall a := by
  obtain ⟨d,mem,eq⟩ := List.mem_map.mp hit
  have ne : d.label ≠ [] := by intro zero;rw [←eq,zero] at hit; exact size.2.2 hit
  exact check_ok ends a d eq.symm ne (List.all_eq_true.mp ok250 d mem)
end Seven.Direct

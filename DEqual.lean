import DDelta
namespace Seven.DDelta
open DTable

theorem closeF (z : Plan d)
 (h : front t z unit cap k v u s D n f = true) :
 DTable.front t z unit cap k v u s D n f=true := by
 induction k generalizing v u s D n f with
 | zero => exact h
 | succ k ih =>
   rw [front,Bool.and_eq_true] at h
   rw [DTable.front,Bool.and_eq_true]
   refine ⟨h.1,List.all_eq_true.mpr ?_⟩
   intro b mb
   have ab := List.all_eq_true.mp h.2 _ mb
   apply Bool.or_eq_true_iff.mpr
   rcases Bool.or_eq_true_iff.mp ab with h | h
   · exact .inl h
   right
   apply List.all_eq_true.mpr
   intro q m
   have hr := List.all_eq_true.mp h _ m
   have eq : s - charge unit b + value unit t q =
       s - charge unit b - unit + ((Tight.read t q.idx).read q.width:Int) := by
     unfold value charged;omega
   simp only [Bool.or_eq_true,decide_eq_true_eq,eq] at hr ⊢
   rcases hr with ((h|h)|((h|h)|h))
   · left;left;right;left;omega
   · exact .inl (.inl (.inr (.inr h)))
   · exact .inl (.inl (.inl h))
   · exact .inl (.inr h)
   · exact .inr (ih h)

theorem closeB (z : Plan d)
 (h : back t z unit cap limit k v u n D low s = true) :
 DTable.back t z unit cap limit k v u n D low s=true := by
 induction k generalizing v u n D low s with
 | zero => exact h
 | succ k ih =>
   rw [back,Bool.and_eq_true] at h
   rw [DTable.back,Bool.and_eq_true]
   refine ⟨h.1,List.all_eq_true.mpr ?_⟩
   intro b mb
   have ab := List.all_eq_true.mp h.2 _ mb
   apply Bool.or_eq_true_iff.mpr
   rcases Bool.or_eq_true_iff.mp ab with h | h
   · exact .inl h
   right
   apply List.all_eq_true.mpr
   intro q m
   have hr := List.all_eq_true.mp h _ m
   have eq : s - charge unit b + value unit t q =
       s - charge unit b - unit + ((Tight.read t q.idx).read q.width:Int) := by
     unfold value charged;omega
   simp only [Bool.or_eq_true,decide_eq_true_eq,eq] at hr ⊢
   rcases hr with ((h|h)|(h|h))
   · left;right;left;omega
   · exact .inl (.inr (.inr h))
   · exact .inl (.inl h)
   · exact .inr (ih h)

end Seven.DDelta

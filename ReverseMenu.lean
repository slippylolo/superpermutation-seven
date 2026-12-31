import ReverseShape
namespace Seven.ReverseArm
open Tight EndCost EndNames DTable
theorem undo (v k : Nat) (hk : k≤6) : shift (shift v k) (6-k)=v := by
 unfold shift
 omega

theorem selected_head (v k : Nat) (lo : 1≤k) (hi : k≤6) :
 (heads (shift v k)).read k = 2*v + if k=6 then 1 else 0 := by
 have h := undo v k hi
 have opts : k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
 rcases opts with rfl | rfl | rfl | rfl | rfl | rfl <;>
   simp [heads,Six.read,cyc,zer] at * <;> omega
private def wid (v a : Nat) (z : Tight.Arc) := if pivot z == v then max a (z.width) else a

theorem upper (xs : List Tight.Arc) (a v : Nat) (z : Tight.Arc) (vz : pivot z=v) (h : z∈xs ∨ z.width≤a) :
    z.width ≤ xs.foldl (wid v) a := by
  induction xs generalizing a with
  | nil => simpa using h
  | cons t ts ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [List.mem_cons] at h
    unfold wid
    rcases h with (rfl|m)|k
    · right; simp [vz]; exact Nat.le_max_right _ _
    · exact .inl m
    · right; split <;> omega

theorem in_choices (z : Tight.Arc) (hz : z ∈ xs) :
    ∃ n,group (pivot z) n ∈ ReverseArm.pack xs ∧ z.width≤n := by
  refine ⟨xs.foldl (wid (pivot z)) 0,?_,upper _ _ _ _ rfl (.inl hz)⟩
  exact List.mem_map.mpr ⟨_,List.mem_eraseDups.mpr (List.mem_map_of_mem hz),rfl⟩

theorem chosen (mem : q∈Tight.read (catalog false b) v) :
 ∃ n,group (pivot q) n∈Tight.read (ReverseArm.choices b) v ∧ q.width≤n := by
 have c : Tight.read (ReverseArm.choices b) v = ReverseArm.pack (Tight.read (catalog false b) v) := by
   cases b <;> simp [ReverseArm.choices,light,heavy,make,Tight.rd,EndCost.build_eq]
 rw [c]
 exact in_choices _ mem

theorem move (mem : q∈Tight.read (catalog false b) v) :
 1≤q.width ∧ q.width≤6 ∧ q.mask=rawMask q.idx (reserve q.width) ∧
 (Tight.read picks (pivot q)).read q.width = q.next := by
 have e : Tight.read (catalog false b) v = DTable.list false b v := by
   cases b <;> simp [catalog,backwardLight,backwardHeavy,Tight.rd,EndCost.build_eq]
 rw [e,DTable.list,List.mem_map] at mem
 obtain ⟨z,_,rfl⟩ := mem
 simp only [pivot,picks,Tight.rd,DTable.row,Bool.false_eq_true,↓reduceIte,Tight.arcs,EndCost.build_eq,Tight.arc]
 refine ⟨by omega,by omega,rfl,?_⟩
 rw [selected_head _ _ (by omega) (by omega)]
 by_cases eqv : z%6=5 <;> simp [EndCost.head,eqv]
end Seven.ReverseArm

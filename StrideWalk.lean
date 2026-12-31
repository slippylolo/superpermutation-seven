import StrideClean
namespace Seven.Stride
set_option maxRecDepth 4096
open Tile EndNames DTable

def Law (go : Walk) := ∀ v u s D n f, ok (go v u s D n f) → Below (go v u s D n f) u

theorem Law.next (h : Law go) : Clean (Stride.next go s D n f) := by
 intro v k w u hz
 unfold Stride.next at hz ⊢
 dsimp only at hz ⊢
 split <;> rename_i eq
 · rw [ite_eq_left eq] at hz;exact h _ _ _ _ _ _ hz
 · exact fun _ e => e

theorem Law.side (h : Law go) : Law (side t z b go) := by
 intro v u s D n f hz
 unfold Stride.side at hz ⊢
 dsimp only at hz ⊢
 split <;> rename_i eq
 · exact fun _ e => e
 · rw [ite_eq_right eq] at hz;exact Stride.scan_clear h.next hz

theorem chain {u a b : Board} {g : Bool}
 (h : ok (if g then if a[1024] then a else b else u.set 1024 true)) :
 g=true ∧ ok a ∧ ok b ∧
   (if g then if a[1024] then a else b else u.set 1024 true)=b := by
 cases g <;> cases e : a[1024] <;> simp [ok,e] at h ⊢
 exact h

theorem pass (z : Plan d) (hz : ok (walk t z (k+1) v u s D n f)) :
 validStop z n f s D=true ∧
 let a := Stride.side t z false (walk t z k) v u s D n f
 ok a ∧ ok (Stride.side t z true (walk t z k) v a s D n f) ∧
 walk t z (k+1) v u s D n f = Stride.side t z true (walk t z k) v a s D n f := by
 rw [walk] at hz ⊢
 exact chain hz

theorem walk_clean (t : Book) (z : Plan d) (k : Nat) : Law (walk t z k) := by
 induction k with
 | zero =>
   intro _ _ _ _ _ _ hz
   rw [walk] at hz ⊢
   split <;> rename_i eq
   · exact fun _ e=>e
   · rw [ite_eq_right eq] at hz;simp [ok] at hz
 | succ k ih =>
   intro _ _ _ _ _ _ hz
   obtain ⟨_,a,b,eq⟩ := pass z hz
   rw [eq]; exact (ih.side _ _ _ _ _ _ b).trans (ih.side _ _ _ _ _ _ a)

theorem move (d : Code) (mem : q∈Tight.read (catalog true b) v) :
 ∃ w,group q.idx w ∈ Tight.read (Stride.choices b) v ∧ 1≤q.width ∧ q.width≤6 ∧ q.width≤w ∧
   q.mask=EndCost.rawMask q.idx (EndCost.reserve q.width) ∧
   q.next=(Tight.read ends q.idx).read q.width := by
 have e : Tight.read (catalog true b) v = DTable.list true b v := by
   cases b <;> simp [catalog,forwardLight,forwardHeavy,Tight.rd,EndCost.build_eq]
 have c : Tight.read (Stride.choices b) v = Tile.pack ((Front.geometry b).read v) := by
   cases b <;> simp [Stride.choices,heavy,Tight.rd,EndCost.build_eq,Tile.moves,Front.geometry]
 rw [e,DTable.list,List.mem_map] at mem
 obtain ⟨z,m,rfl⟩ := mem
 obtain ⟨w,h,le⟩ := Tile.in_choices z m
 rw [c]
 simp only [DTable.row,↓reduceIte,Tight.arcs,EndCost.build_eq]
 have same := Tight.table_props d z
 rw [Tile.index_row] at same
 have ok := Tile.row_ok d (z/6) (z%6+1) (by omega) (by omega)
 exact ⟨w,h,by simp only [Tight.arc];omega,by simp only [Tight.arc];omega,le,
    same.2.1.symm.trans ok.2.1,same.1.symm.trans ok.1⟩

end Seven.Stride

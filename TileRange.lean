import TileBoard

namespace Seven.Tile
open EndCost EndNames Tight

def row (d : Code) (v j : Nat) := (Front.graph d).rows.read (6*v+(j-1))
def value (d : Code) (v j : Nat) := ((LongScan.table d.c false).get v j).pay

theorem row_ok (d : Code) (v j : Nat) (lo : 1 ≤ j) (hi : j ≤ 6) :
    (row d v j).next=(Tight.read ends v).read j ∧
    (row d v j).mask=rawMask v (reserve j) ∧
    (row d v j).value=(value d v j:Int)-d.c.unit := by
  have t := Tight.table_props d (6*v+(j-1))
  have q : (6*v+(j-1))/6=v := by omega
  have r : (6*v+(j-1))%6+1=j := by omega
  simp only [Tight.arc,occupiedBy,q,r] at t
  refine ⟨?_,t.2⟩
  rw [row,t.1]
  simp only [Tight.rd,ends,build_eq,exits,arcs,Tight.arc]
  have cases' : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Six.read]

theorem price (d : Code) (u : Board) (v : Nat) :
    Tight.read (prices d u) v =
      ⟨Tight.read (Tight.dues d) v,cash (Tight.read (Tight.dues d) v)
      (allowed u (Tight.read classes v))⟩ := by
  simp only [prices,Tight.rd,build_eq]

theorem allowed_le (u : Board) (c : Tags) : allowed u c ≤ 6 := by unfold allowed;grind

theorem pay_le (d : Code) (v k j : Nat) (lo : 0 < k) (hi : j ≤ 6) (kj : k ≤ j) :
    value d v k ≤ cash (Tight.read (Tight.dues d) v) j := by
  rw [cash,ite_eq_right (by omega),Tight.dues_eq d _ _ (by omega) hi]
  exact LongScan.payMono _ _ _ _ _ kj

private def wid (v a z : Nat) := if z/6 == v then max a (z%6+1) else a

theorem upper (xs : List Nat) (a v z : Nat) (vz : z/6=v) (h : z∈xs ∨ z%6+1≤a) :
    z%6+1 ≤ xs.foldl (wid v) a := by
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

theorem in_choices (z : Nat) (hz : z ∈ xs) :
    ∃ n,group (z/6) n ∈ Tile.pack xs ∧ z%6+1≤n := by
  refine ⟨xs.foldl (wid (z/6)) 0,?_,upper _ _ _ _ rfl (.inl hz)⟩
  exact List.mem_map.mpr ⟨_,List.mem_eraseDups.mpr (List.mem_map_of_mem hz),rfl⟩

theorem in_starts (z : Nat) (hz : z < 30240) : group (z/6) 6 ∈ Tile.starts :=
  List.mem_map_of_mem (List.mem_range.mpr (show z/6<5040 by omega))

theorem index_row (d : Code) (z : Nat) :
    (Front.graph d).rows.read z = row d (z/6) (z%6+1) := by
  simp only [row,show 6*(z/6)+(z%6+1-1)=z by omega]

end Seven.Tile

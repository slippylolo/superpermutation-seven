import SevenPlus.PairWords
namespace Seven.Pairs
open Prefix Dense
abbrev D := Ends.D

structure Connect (p m t : List Row) : Prop where
  v : Valid (p++m++t)
  head : p ≠ []
  mid : m ≠ []
  tail : t ≠ []
  total : 22 ≤ D p+D m+D t
  peaks : D m ≤ -max (D p) (D t)
  first : Ends.Falling m
  last : Ends.LowSuffix m

theorem Connect.fromBridge (h : Ends.Extrema w p f b t) (j : Ends.Bridge w p f b t m)
    (v : Valid w) (hi : 22 ≤ Ends.D w) : Connect p m t := by
  have e := (j.parts h v).1
  have n := h.peaks
  refine ⟨e ▸ v,?_,j.nonempty,?_,?_,j.upper,j.forward,j.reverse⟩
  · intro bad; rw [bad,Ends.D_nil] at n; omega
  · intro bad; rw [bad,Ends.D_nil] at n; omega
  · simpa [e,Ends.D_append,D,Int.add_assoc] using hi

theorem Connect.parts (h : Connect p m t) : Valid p ∧ Valid m ∧ Valid t :=
  ⟨h.v.parts.1.parts.1,h.v.parts.1.parts.2,h.v.parts.2⟩

theorem Connect.dis (h : Connect p m t) : Ends.differentParts p t := by
  intro x hx y hy
  apply Ends.distinctParts h.v x _ y hy
  simp only [states,List.flatMap_append]
  exact List.mem_append_left _ hx

theorem back_ne (h : u ≠ []) : back u ≠ [] := by
  intro bad;have := back_length u;rw [bad] at this
  exact h (List.length_eq_zero_iff.mp this.symm)

theorem Connect.mirrored (h : Connect p m t) : Connect (back t) (back m) (back p) := by
  have v := h.v.mirror
  simp only [back_append,←List.append_assoc] at v
  have sz := h.parts.2.1.sizes
  refine ⟨v,back_ne h.tail,back_ne h.mid,back_ne h.head,?_,?_,
        Ends.backward_falls h.last sz,?_⟩
  · have := h.total
    simp only [D,Ends.D_back] at *;omega
  · simpa only [D,Ends.D_back,Int.max_comm] using h.peaks
  · intro a b eq
    have e : m = back b ++ back a := by rw [←back_back sz,eq,back_append]
    simpa [Ends.D_back] using h.first _ _ e

abbrev permute (π : Rename.Perm) (w : List Row) := w.map (Rename.row π)

@[simp] theorem drift_map (π : Rename.Perm) (w : List Row) : Ends.D (permute π w) = Ends.D w := by
  simp [Ends.D,permute]

theorem Connect.renamed (h : Connect p m t) (π : Rename.Perm) :
    Connect (permute π p) (permute π m) (permute π t) := by
  have v := Rename.valid_map π _ h.v
  simp only [List.map_append] at v
  refine ⟨v,by simpa [permute] using h.head,by simpa [permute] using h.mid,
      by simpa [permute] using h.tail,by simpa [D] using h.total,by simpa [D] using h.peaks,?_,?_⟩
  · intro a b eq
    obtain ⟨x,y,e,rfl,rfl⟩ := List.map_eq_append_iff.mp eq
    change Ends.D (permute π x) ≤ 0;rw [drift_map]; exact h.first x y e
  · intro a b eq
    obtain ⟨x,y,e,rfl,rfl⟩ := List.map_eq_append_iff.mp eq
    change Ends.D (permute π y) ≤ 0;rw [drift_map]; exact h.last x y e

end Seven.Pairs

import SevenPlus.Connect
namespace Seven.Pairs
open Prefix Dense ShortHoles

theorem pair_move (r t : Row) (v : Valid [r,t]) :
    asWord t.1 ∈ moves (endpoint (Micro.token r)) := by
  have sr := v.sizes r (by simp)
  have st := v.sizes t (by simp)
  have rm : last r ∈ visits r :=
    List.mem_map.mpr ⟨_,List.mem_range.mpr (by unfold sized at sr;omega),rfl⟩
  have tm : t.1 ∈ visits t :=
    List.mem_map.mpr ⟨0,List.mem_range.mpr (by unfold sized at st;omega),rotate_zero _⟩
  have ne := Ends.distinctParts (p:=[r]) (q:=[t]) v (last r) (by simpa [states] using rm)
    t.1 (by simpa [states] using tm)
  have m := asWord_move _ _ ne
  have d := v.edges [] r t [] rfl
  unfold seam at d
  rw [d] at m
  obtain ⟨j,eq⟩ := (distance_two _ _ (asWord_nd _)).mp m
  rw [end_word r sr]
  exact List.mem_map.mpr ⟨j,List.mem_finRange _,eq.symm⟩

theorem adjacent (v : Valid (l++r::t::z)) :
    asWord t.1 ∈ moves (endpoint (Micro.token r)) :=
  pair_move _ _ (Valid.parts (l:=[r,t]) (r:=z) v.parts.2).1

theorem rawSteps (rs : List Row) (q : Row) (v : Valid (rs++[q])) :
    links (asWord q.1) (raw rs) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    have sz := v.sizes r (by simp)
    refine ⟨sz.1,sz.2,?_,ih (Valid.parts (l:=[r]) (r:=rs++[q]) v).2⟩
    cases rs with
    | nil => exact pair_move _ _ v
    | cons t ts => exact adjacent (l:=[]) (z:=ts++[q]) v

theorem Connect.path (h : Connect p m t) : Path (raw p) (raw m) (raw t) := by
  obtain ⟨vp,vm,vt⟩ := h.parts
  refine ⟨by simpa [raw] using h.mid,?_,?_,raw_simple vm,?_,?_,by simpa [raw_drift] using h.peaks⟩
  · obtain ⟨l,r,e⟩ : ∃ l r, p=l++[r] :=
      ⟨p.dropLast,p.getLast h.head,(List.dropLast_concat_getLast h.head).symm⟩
    cases m with
    | nil => exact False.elim (h.mid rfl)
    | cons q qs =>
      have pair := adjacent (l:=l) (r:=r) (t:=q) (z:=qs)
        (by simpa [e,List.append_assoc] using h.v.parts.1)
      simpa [Pairs.first,stop,e,Micro.token] using pair
  · cases t with
    | nil => exact False.elim (h.tail rfl)
    | cons q qs =>
      have sub : Valid (p++((m++[q])++qs)) := by simpa [List.append_assoc] using h.v
      exact rawSteps m q sub.parts.2.parts.1
  · rw [← raw_append]
    apply raw_apart (p++t) m (by intro k hk; rcases List.mem_append.mp hk with a|a
                                 · exact vp.sizes k a
                                 · exact vt.sizes k a) vm.sizes
    intro x hx y hy
    simp only [states,List.flatMap_append,List.mem_append] at hx
    rcases hx with hx | hx
    · exact Ends.distinctParts h.v.parts.1 x hx y hy
    · have v : Valid (p++(m++t)) := by simpa [List.append_assoc] using h.v
      exact Ne.symm (Ends.distinctParts v.parts.2 y hy x hx)
  · intro a b eq
    obtain ⟨x,y,e,hx,hy⟩ := List.map_eq_append_iff.mp eq
    change raw x = a at hx
    rw [←hx,raw_drift,raw_drift,raw_drift,raw_drift]
    have lo := h.first x y e
    have hi := h.last x y e
    have d := h.total
    unfold D at d
    rw [e,Ends.D_append] at d ⊢
    omega

end Seven.Pairs

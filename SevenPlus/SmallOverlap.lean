import SevenPlus.ExtremalEnds
namespace Seven.Ends
open Prefix Dense ShortHoles

theorem least (w : List Row) (v : Valid w) (high : 21 ≤ D w) : 13 ≤ w.length := by
  apply Classical.byContradiction
  intro bad
  cases w with
  | nil => simp at high
  | cons r l =>
    obtain ⟨ps,n,tr,tk⟩ := ShortMotifs.encodeRows r l v.sizes v.edges v.simple
    have h := short_bound ps (asWord r.1) (by omega) (by rw [tr];exact asWord_simple _ v.simple)
    have s := count_holes ps (asWord r.1)
    rw [tr,List.length_map,n] at s
    unfold D at high
    unfold bound at h
    repeat' first | omega | split at h

def Catalogued (u : List Row) :=
  ∃ r rs, u = r::rs ∧ Micro.normalized r.1 u ∈ OpenSearch.short

theorem shortEnd (u : List Row) (v : Valid u) (short : u.length ≤ 20)
    (high : 21 ≤ D u) : Catalogued u := by
  cases u with
  | nil => simp at high
  | cons r rs =>
    refine ⟨r,rs,rfl,?_⟩
    have mem := OpenSearch.classifiedRows r rs v.sizes v.edges v.simple
      (Or.inl ⟨short,by unfold D at high; omega⟩)
    rwa [OpenSearch.catalogue,ite_eq_left short] at mem

theorem overlap27 (w p f b t c : List Row) (h : Extrema w p f b t) (v : Valid w)
    (hi : 21 ≤ D w) (sp : p.length ≤ 20) (st : t.length ≤ 20)
    (left : p=b++c) (right : t=c++f) : w.length ≤ 27 := by
  have validP := (h.left ▸ v).parts.1
  have low := h.before [] b rfl
  have high := h.peaks.1
  rw [left,D_append] at high
  have := least c (left ▸ validP).parts.2 (by omega)
  rw [left,List.length_append] at sp
  rw [right,List.length_append] at st
  rw [h.left,left,List.length_append,List.length_append]
  omega

structure Bridge (w p f b t m : List Row) : Prop where
  splitB : b = p++m
  splitF : f = m++t
  nonempty : m ≠ []
  forward : Falling m
  reverse : LowSuffix m
  minimum : ∀ a z, m = a++z → D m ≤ D a
  drift : D m = D w-D p-D t
  upper : D m ≤ -max (D p) (D t)
  head : Catalogued (back p)
  tail : Catalogued t

theorem bridge_of_split (h : Extrema w p f b t) (v : Valid w)
    (hi : 21 ≤ D w) (sp : p.length ≤ 20) (st : t.length ≤ 20)
    (e : b=p++m) (g : f=m++t) : Bridge w p f b t m := by
  have front : Falling m := fun a z eq => h.after a (z++t) (by rw [g,eq,List.append_assoc])
  have rear : LowSuffix m := fun a z eq => h.before (p++a) z (by rw [e,eq,List.append_assoc])
  have peak := h.peaks
  have drift : D m = D w-D p-D t := by rw [h.left,g,D_append,D_append]; omega
  have top : D m ≤ -max (D p) (D t) := by omega
  have nz : m ≠ [] := by intro q; rw [q,D_nil] at drift; omega
  have low : ∀ a z, m = a++z → D m ≤ D a := by
    intro a z eq; have := rear a z eq; rw [eq,D_append];omega
  refine ⟨e,g,nz,front,rear,low,drift,top,?_,?_⟩
  · exact shortEnd _ (h.left ▸ v).parts.1.mirror (by simpa) (by rw [D_back]; omega)
  · exact shortEnd t (h.right ▸ v).parts.2 st (by omega)

theorem separate (h : Extrema w p f b t) (v : Valid w) (hi : 21 ≤ D w)
    (sp : p.length ≤ 20) (st : t.length ≤ 20) (large : 28 ≤ w.length) :
    ∃ m, Bridge w p f b t m := by
  rcases List.append_eq_append_iff.mp (h.left.symm.trans h.right) with
    ⟨m,e,g⟩ | ⟨c,e,g⟩
  · exact ⟨m,bridge_of_split h v hi sp st e g⟩
  · have := overlap27 _ _ _ _ _ _ h v hi sp st e g
    omega

end Seven.Ends

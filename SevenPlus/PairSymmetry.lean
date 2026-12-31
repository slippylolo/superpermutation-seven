import SevenPlus.Connect
namespace Seven.Pairs
open ShortHoles Prefix Dense

private theorem digits_all (v u : V) {a : Nat} (h : a ∈ digits (asWord u)) :
    a ∈ digits (asWord v) := by
  rw [asWord_digits] at h ⊢
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  apply List.mem_map.mpr
  refine ⟨x,?_,rfl⟩
  by_cases hx : x ∈ v.val
  · simp [completed,hx]
  · simp [completed,missing_unique v x hx]

private theorem eq_on (xs : List Nat) (f g : Nat → Nat) (e : xs.map f = xs.map g)
    (h : a ∈ xs) : f a = g a := by
  induction xs with
  | nil => contradiction
  | cons u xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact (List.cons.inj e).1
    · exact ih (List.cons.inj e).2 h

theorem sameRenaming (v u : V) (f g : Nat → Nat)
    (he : relabel f (asWord v) = relabel g (asWord v)) :
    relabel f (asWord u) = relabel g (asWord u) := by
  have e : (digits (asWord v)).map f = (digits (asWord v)).map g := congrArg digits he
  have q : (digits (asWord u)).map f = (digits (asWord u)).map g :=
    List.map_congr_left fun _ h => eq_on _ f g e (digits_all v u h)
  simp only [digits,List.map_cons,List.map_nil,List.cons.injEq] at q
  simp only [relabel,Word.mk.injEq]
  grind

theorem rawPerm (π : Rename.Perm) (w : List Row) :
    raw (permute π w) = (raw w).map (mapping (Rename.symbol π)) := by
  simp only [raw,permute,List.map_map]
  apply List.map_congr_left
  intro r _
  simp [Rename.row,Micro.token,mapping,Rename.asWord_map]

theorem normalizes (r : Row) (rs : List Row) :
    raw (permute (Rename.normalize r.1) (r::rs)) = Micro.normalized r.1 (r::rs) := by
  rw [rawPerm]
  simp only [raw,Micro.normalized,List.map_map]
  apply List.map_congr_left
  intro t _
  have e : relabel (Rename.symbol (Rename.normalize r.1)) (asWord r.1) =
      relabel (Micro.name r.1) (asWord r.1) := by
    rw [← Rename.asWord_map,Rename.normalized_word,Micro.name_unit]
  exact congrArg (fun w => (w,t.2)) (sameRenaming _ t.1 _ _ e)

theorem normPerm (π : Rename.Perm) (w : List Row) :
    normalize (raw (permute π w)) = normalize (raw w) := by
  cases w with
  | nil => rfl
  | cons r rs =>
    change Micro.normalized (Rename.state π r.1) (permute π (r::rs)) =
      Micro.normalized r.1 (r::rs)
    simp only [permute,Micro.normalized,List.map_map]
    apply List.map_congr_left
    intro t _
    have e : relabel (Micro.name (Rename.state π r.1) ∘ Rename.symbol π) (asWord r.1) =
        relabel (Micro.name r.1) (asWord r.1) := by
      change relabel _ (relabel (Rename.symbol π) _) = _
      rw [← Rename.asWord_map,Micro.name_unit,Micro.name_unit]
    change (relabel _ (asWord (Rename.state π t.1)),t.2) = _
    rw [Rename.asWord_map]
    exact congrArg (fun w => (w,t.2)) (sameRenaming _ t.1 _ _ e)

theorem unmap (r : Row) (rs : List Row) :
    (normalize (raw (r::rs))).map (mapping (labels (asWord r.1))) = raw (r::rs) := by
  change (Micro.normalized r.1 (r::rs)).map _ = _
  simp only [Micro.normalized,raw,List.map_map]
  apply List.map_congr_left
  intro t _
  have e : relabel (labels (asWord r.1) ∘ Micro.name r.1) (asWord r.1) =
      relabel id (asWord r.1) := by
    change relabel _ (relabel (Micro.name r.1) _) = _
    rw [Micro.name_unit]
    rfl
  exact congrArg (fun w => (w,t.2)) (sameRenaming _ t.1 _ _ e)

theorem mapBack (π : Rename.Perm) (w : List Row) :
    back (permute π w) = permute π (back w) := by
  simp only [permute,back,← List.map_reverse,List.map_map]
  apply List.map_congr_left
  intro t _
  change (rev (rotate (Rename.state π t.1) (t.2-1)), t.2) =
    (Rename.state π (rev (rotate t.1 (t.2-1))), t.2)
  rw [← Rename.rotate_map]
  congr 1
  exact Subtype.ext List.map_reverse.symm

theorem normalizedBack (w : List Row) (v : Valid w) (nonempty : w ≠ []) :
    normalize (mirror (normalize (raw (back w)))) = normalize (raw w) := by
  obtain ⟨π,e⟩ : ∃ π, raw (permute π (back w)) = normalize (raw (back w)) := by
    cases h : back w with
    | nil => exact False.elim (back_ne nonempty h)
    | cons r rs => exact ⟨_,normalizes r rs⟩
  rw [←e,← raw_back (Rename.valid_map π _ v.mirror).sizes,mapBack,back_back v.sizes,normPerm]

end Seven.Pairs

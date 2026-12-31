import SevenPlus.EndRename
import SevenPlus.EndGate

namespace Seven.EndNames
open ClassTree Prefix

theorem rank_code (v : V) : rank (code Fin.val v) = Index.vId v := by
  change rank ((completed v).map Fin.val) = Index.rank (asWord v)
  rw [← asWord_digits]
  generalize asWord v = w
  cases w; rfl

theorem tail_law {r : Row} {rs : List Row} (h : lawful (r::rs)) : lawful rs := by
  cases rs with
  | nil => trivial
  | cons => exact h.2.2

theorem suffix_law {a rs : List Row} (h : lawful rs) (s : a.IsSuffix rs) : lawful a := by
  obtain ⟨l,rfl⟩ := s
  induction l with
  | nil => exact h
  | cons x l ih => exact ih (tail_law h)

private theorem gap_code (v u : V) (d : delta v u = 2 ∨ delta v u = 3) :
    Beginnings.gap (code Fin.val v) (code Fin.val u) = delta v u := by
  have fit : Fits v.val u.val (delta v u) := search_ok _ _ _
  have h := fit 0 (by simp; omega)
  have lt : delta v u < v.val.length := by simp [v.property.1]; omega
  have ul : 0 < u.val.length := by simp [u.property.1]
  have two : 2 < v.val.length := by simp [v.property.1]
  have eq : v.val[delta v u] = u.val[0] := by simpa [lt,ul] using h
  unfold Beginnings.gap
  simp [code,whole,v.property.1,u.property.1,←eq]
  split
  · rename_i he
    exact v.property.2.getElem_inj.mp (Fin.ext he)
  · grind

theorem weight_named (rs : List Row) (h : lawful rs) : weight (names rs) = units rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => rfl
    | cons t ts =>
      have e : Beginnings.gap (Beginnings.finalVisit (token Fin.val r)) (token Fin.val t).1 =
          seam r t := by
        simp only [Beginnings.finalVisit,token,rotates]
        exact gap_code _ _ h.2.1.1
      change 1 + (_-2) + weight (names (t::ts)) = _
      rw [e,ih h.2.2]
      simp only [units,heavies,List.length_cons]; omega

theorem height_named (rs : List Row) (h : lawful rs) : height (names rs) = score rs := by
  have size : ((names rs).map Prod.snd).sum = (states rs).length := by
    clear h
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [names,List.map_cons,List.sum_cons,states_cons,List.length_append,visits,
        List.length_map,List.length_range] at *
      rw [ih]; rfl
  unfold height score
  rw [size,weight_named rs h]

private theorem bit_row (r : Row) (h : sized r) (i : Nat) :
    (rowMask (token Fin.val r)).testBit i = true ↔
      i ∈ (visits r).map (fun v => Index.cId (cls v)) := by
  have m := (Dense.encoding.accurate Index.cls (fun _ => 1) r.1 r.2 h.2).1 i
  change (Fast.reference Index.cls (fun _ => 1) (Index.vId r.1) r.2).mask.testBit i = true ↔
      i ∈ (visits r).map (fun v => Index.cls (Index.vId v)) at m
  simpa only [rowMask,token,rank_code,Index.cls_eq] using m

theorem mask_rows (rs : List Row) (h : lawful rs) (i : Nat) :
    (mask (names rs)).testBit i = true ↔ ∃ k, hits cls (states rs) k ∧ Index.cId k = i := by
  suffices (mask (names rs)).testBit i = true ↔
      i ∈ (states rs).map (fun v => Index.cId (cls v)) by
    rw [this]
    simp only [hits,List.mem_map]
    grind
  induction rs with
  | nil => simp [mask,names,states]
  | cons x xs ih =>
    change (rowMask (token Fin.val x) ||| mask (names xs)).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,bit_row x (lawfulHead _ _ h),ih (tail_law h)]
    simp

theorem fixed (d : Code) (h : lawful a) (name : names a = d.label)
    (m : d.c.mask = mask d.label) : d.c.fixed (states a) := by
  intro i
  rw [m,←name,mask_rows a h]
  exact ⟨fun ⟨k,mem,e⟩ => Index.cId_inj e ▸ mem,fun mem => ⟨i,mem,rfl⟩⟩

end Seven.EndNames

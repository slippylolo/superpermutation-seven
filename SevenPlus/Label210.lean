import SevenPlus.Short210
namespace Seven.Reflection.Short210
open Prefix Beginnings.Tip210

theorem distinctLabels : (labels.map Label.prior).Nodup := by decide +kernel

theorem leafSizes : labels.all (fun lab =>
    lab.plan != 0 && (lab.prior.length == 1 || lab.prior.length == 2)) = true := by decide +kernel

private theorem countStates (rs : List Row) (f : Naming) :
    (states rs).length = ((rs.map (token f)).map Prod.snd).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [states_cons,List.length_append,visits,List.length_map,List.length_range,
      List.map_cons,List.sum_cons,ih]
    rfl

theorem tipSize (h : Profile x rs b) (e : (terminal rs).map (token f) = tip) :
    units (terminal rs) = 20 ∧ score (terminal rs) = 40 := by
  have len : (terminal rs).length = 20 := by
    have := congrArg List.length e
    simpa [tip,rest] using this
  have sz : (states (terminal rs)).length = 112 := by
    rw [countStates _ f,e]; decide +kernel
  have best := bestScore rs
  have top := h.top
  have big : 38 ≤ score (terminal rs) := by omega
  unfold score units at big ⊢
  omega

private theorem step (r t : Row) (ts : List Row) :
    units (r::t::ts) = 1 + (seam r t - 2) + units (t::ts) := by
  simp only [units,heavies,List.length_cons]; omega

theorem classified (h : Profile x rs b) (mn : x.minimal) (f : Naming)
    (inj : Function.Injective f) (e : (terminal rs).map (token f) = tip) :
    (∃ l s t ts, b = l ++ [s] ∧ terminal rs = t::ts ∧ seam s t = 3) ∨
    ∃ l prior lab, b = l ++ prior ∧ lab ∈ labels ∧
      lab.prior = prior.map (token f) ∧
      lab.cost = units (prior ++ terminal rs) ∧
      lab.offset = score (prior ++ terminal rs) - score (terminal rs) := by
  obtain ⟨l,r,s,t,ts,eh,et,alt⟩ := split h mn f inj e
  rcases alt with heavy|⟨d,which⟩
  · left; exact ⟨l++[r],s,t,ts,by simpa using eh,et,heavy⟩
  right
  obtain ⟨sz,_⟩ := tipSize h e
  rw [et] at sz
  rcases which with ⟨u,m⟩|⟨u,m⟩
  · have k : s.2 = 1 := congrArg Prod.snd u
    obtain ⟨lab,mem,props⟩ := List.any_eq_true.mp m
    simp only [Bool.and_eq_true,beq_iff_eq] at props
    refine ⟨l++[r],[s],lab,by simpa using eh,mem,props.2,?_,?_⟩
    · simp only [et,List.singleton_append,step,d,sz]; omega
    · simp only [et,List.singleton_append,scoreStep,d,k]; omega
  · have k : s.2 = 2 := congrArg Prod.snd u
    have seamSize := Guard.seamAt l r s (terminal rs)
      (show packed (l++r::s::terminal rs) by
        have pk := h.packedRows
        rw [h.split,eh] at pk
        simpa using pk)
    change seam r s = 2 ∨ seam r s = 3 at seamSize
    obtain ⟨lab,mem,props⟩ := List.any_eq_true.mp m
    simp only [Bool.and_eq_true,beq_iff_eq] at props
    refine ⟨l,[r,s],lab,eh,mem,props.2,?_,?_⟩
    · simp only [et,List.cons_append,List.nil_append,step,d,sz]; omega
    · simp only [et,List.cons_append,List.nil_append,scoreStep,d,k]; omega
end Seven.Reflection.Short210

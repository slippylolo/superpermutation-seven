import SevenPlus.SearchSound
import SevenPlus.MotifRows

namespace Seven.OpenSearch
open ShortHoles

def admissible (n : Nat) (x : Int) :=
  (n ≤ 20 ∧ 0 ≤ x) ∨ (21 ≤ n ∧ n ≤ 28 ∧ 0 < x)

def catalogue (n : Nat) := if n ≤ 20 then short else long

theorem classifiedSteps (ps : List Step) (x : Word) (valid : (trace x ps).Pairwise Apart)
    (ad : admissible ps.length (4*(trace x ps).length-21*((ps.length : Int)+1))) :
    Micro.tokens unit ps ∈ catalogue ps.length := by
  rcases ad with ⟨n,h⟩ | ⟨lo,hi,h⟩
  · rw [catalogue,ite_eq_left n,short]
    refine List.mem_flatMap.mpr ⟨ps.length,List.mem_range.mpr (by omega),?_⟩
    exact exact_sound ps x 21 false (by omega) valid (by omega) (by simp)
  · rw [catalogue,ite_eq_right (show ¬ps.length≤20 by omega),long]
    refine List.mem_flatMap.mpr ⟨ps.length-21,List.mem_range.mpr (by omega),?_⟩
    rw [show 21+(ps.length-21)=ps.length by omega]
    exact exact_sound ps x 22 false hi valid (by omega) (by simp)

theorem classified (x : V) (xs : List V) (hg : Cuts.good (x::xs))
    (ad : admissible (openCost (x::xs)).toNat (Cuts.score (x::xs))) :
    ∃ ps : List Step, openCost (x::xs) = ps.length ∧
      trace (asWord x) ps = (x::xs).map asWord ∧
      (Micro.tokens (asWord x) ps).map (Micro.rename (Micro.name x)) ∈
        catalogue (openCost (x::xs)).toNat := by
  obtain ⟨n,hc,hw⟩ := asWord_walk x xs hg.2.1 hg.2.2
  have sp := asWord_simple _ hg.2.1
  obtain ⟨ps,l,tr⟩ := encode hw sp
  change trace (asWord x) ps = (x::xs).map asWord at tr
  refine ⟨ps, by omega,tr,?_⟩
  have count : (openCost (x::xs)).toNat = ps.length := by omega
  rw [← Micro.tokens_name,Micro.name_unit,count]
  apply classifiedSteps ps (asWord x) (by rwa [tr])
  rw [tr,List.length_map,← count]
  unfold Cuts.score Cuts.earning Cuts.charge at ad
  unfold admissible at ad ⊢
  omega

open Prefix ClassTree

theorem classifiedRows (r : Row) (rs : List Row)
    (sizes : ∀ t ∈ r::rs, sized t) (links : ShortMotifs.edges (r::rs))
    (sp : simple cls (states (r::rs)))
    (ad : admissible (r::rs).length (4*(states (r::rs)).length-21*(((r::rs).length : Int)+1))) :
    Micro.normalized r.1 (r::rs) ∈ catalogue (r::rs).length := by
  obtain ⟨ps,l,tr,tk⟩ := ShortMotifs.encodeRows r rs sizes links sp
  rw [Micro.normalized,← tk,← Micro.tokens_name,Micro.name_unit,← l]
  refine classifiedSteps ps (asWord r.1) ?_ ?_
  · rw [tr]; exact asWord_simple _ sp
  · rwa [l,tr,List.length_map]

end Seven.OpenSearch

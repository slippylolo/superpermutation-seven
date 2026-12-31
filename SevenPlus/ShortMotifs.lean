import SevenPlus.Motif13
import SevenPlus.Motif16
import SevenPlus.MicroRows
import SevenPlus.Cuts

namespace Seven.ShortMotifs
open ShortHoles

theorem profiles (ps : List Step) (x : Word) (small : ps.length ≤ 17)
    (valid : (trace x ps).Pairwise Apart)
    (pos : 21*(ps.length+1) < 4*(trace x ps).length) :
    (ps.length = 13 ∧ holes ps = 4) ∨ (ps.length = 16 ∧ holes ps = 6) := by
  have h := short_bound ps x (by omega) valid
  have c := count_holes ps x
  unfold bound at h
  repeat' first | omega | split at h

theorem steps (ps : List Step) (x : Word) (small : ps.length ≤ 17)
    (valid : (trace x ps).Pairwise Apart)
    (pos : 21*(ps.length+1) < 4*(trace x ps).length) :
    Micro.tokens unit ps ∈ prototypes := by
  have ok : ∃ c, check ps.length (holes ps) unit [] [] c = true := by
    rcases profiles ps x small valid pos with ⟨n,b⟩ | ⟨n,b⟩
    · rw [n,b]; exact checked13
    · rw [n,b]; exact checked16
  obtain ⟨c,hc⟩ := ok
  exact sound ps unit (holes ps) [] [] c (by omega) (by omega)
    (normalize x ps valid) (by simp) hc

theorem classified (x : V) (xs : List V) (hg : Cuts.good (x::xs))
    (small : openCost (x::xs) ≤ 17) (pos : 0 < Cuts.score (x::xs)) :
    ∃ ps : List Step, openCost (x::xs) = ps.length ∧
      trace (asWord x) ps = (x::xs).map asWord ∧
      (Micro.tokens (asWord x) ps).map (Micro.rename (Micro.name x)) ∈ prototypes := by
  obtain ⟨n,hc,hw⟩ := asWord_walk x xs hg.2.1 hg.2.2
  have sp := asWord_simple _ hg.2.1
  obtain ⟨ps,l,tr⟩ := encode hw sp
  change trace (asWord x) ps = (x::xs).map asWord at tr
  refine ⟨ps,by omega,tr,?_⟩
  rw [← Micro.tokens_name,Micro.name_unit]
  apply steps ps (asWord x) (by omega) (by rwa [tr])
  rw [tr,List.length_map]
  unfold Cuts.score Cuts.earning Cuts.charge at pos
  omega

end Seven.ShortMotifs

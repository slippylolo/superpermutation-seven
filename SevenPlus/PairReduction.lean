import SevenPlus.PairBridge
import SevenPlus.PairSymmetry
import SevenPlus.TipRule
namespace Seven.Pairs
open Prefix Dense

structure PricedPlacement (p m t : List Row) (π : Rename.Perm) (z : Pair) : Prop where
  inScope : z ∈ eligible active
  passed : z.code ∈ approved
  connected : Connect (permute π p) (permute π m) (permute π t)
  head : raw (permute π p) = left z.a
  tail : raw (permute π t) = right z.b z.k

theorem ordered (all : testAll active = true) (h : Connect p m t) (a b : Nat)
    (activeA : a ∈ active) (activeB : b ∈ active)
    (one : tip a = normalize (raw (back p))) (two : tip b = normalize (raw t))
    (order : b ≤ a) : ∃ π z, PricedPlacement p m t π z := by
  obtain ⟨π,e⟩ : ∃ π, raw (permute π p) = normalize (raw p) := by
    cases p with
    | nil => exact False.elim (h.head rfl)
    | cons r rs => exact ⟨_,normalizes r rs⟩
  have h' := h.renamed π
  have pa : raw (permute π p) = left a := by
    rw [left,one,normalizedBack p h.parts.1 h.head,e]
  have n := normPerm π t
  obtain ⟨k,small,pb⟩ : ∃ k < 5040, raw (permute π t) = right b k := by
    cases eq : permute π t with
    | nil => exact False.elim (h'.tail eq)
    | cons r rs =>
      refine ⟨Index.vId r.1,Index.vId_lt _,?_⟩
      have key : word (Index.vId r.1) = asWord r.1 := Index.word_eq _
      rw [right,two,←n,eq,key,unmap]
  have mem := placed a b k activeA activeB small order (by
    rw [←pa,←pb]; exact raw_apart _ _ h'.parts.1.sizes h'.parts.2.2.sizes h'.dis)
  have direct := h'.path
  have reverse := h'.mirrored.path
  rw [pa,pb] at direct
  rw [raw_back h'.parts.2.2.sizes,raw_back h'.parts.1.sizes,pa,pb] at reverse
  exact ⟨π,⟨a,b,k⟩,mem,placement_sound _ all mem direct reverse,h',pa,pb⟩

theorem reduce (ok : tipCheck = true) (all : testAll active = true)
    (h : Ends.Extrema w p f b t) (j : Ends.Bridge w p f b t m)
    (v : Valid w) (hi : 22 ≤ Ends.D w) :
    (∃ π z, PricedPlacement p m t π z) ∨
    (∃ π z, PricedPlacement (back t) (back m) (back p) π z) := by
  have g := Connect.fromBridge h j v hi
  have z := h.peaks
  obtain ⟨i,iok,ie⟩ := tipCoverage ok j.head (by rw [Ends.D_back];omega) h.first
  obtain ⟨k,kok,ke⟩ := tipCoverage ok j.tail (by omega) h.last
  by_cases order : k ≤ i
  · exact Or.inl (ordered all g i k iok kok ie ke order)
  · exact Or.inr (ordered all g.mirrored k i kok iok
          (by rwa [back_back g.parts.2.2.sizes]) ie (by omega))

end Seven.Pairs

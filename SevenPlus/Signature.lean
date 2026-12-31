import AlmanacDefs
import SevenPlus.Walk

namespace Seven
abbrev W := Almanac.Word 7
abbrev V := {x : W // x.length = 6 ∧ x.Nodup}

structure Catalogue (K : Type) (cls : V → K) where
  univ : List K
  nodup : univ.Nodup
  full : ∀ a, a ∈ univ
  size : univ.length = 720
  marks : List (V × V)
  distinct : marks.Nodup
  count : marks.length = 5040
  balance : ClassTree.balanced marks
  internal : ∀ e ∈ marks, cls e.1 = cls e.2
  covers : ∀ a, ∃ e ∈ marks, cls e.1 = a
  required : ∀ e ∈ marks, ∃ p : W, p.length = 7 ∧ p.Nodup ∧
    p.take 6 = e.1.val ∧ p.drop 1 = e.2.val
end Seven

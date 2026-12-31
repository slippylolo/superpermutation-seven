import SevenPlus.WordTree
import SevenPlus.Permutations

namespace Seven
open ClassTree

theorem reduction (w : Almanac.Word 7) (sup : Almanac.IsSuperpermutation 7 w) :
    ∃ p ws, p ≠ [] ∧ simple cls p ∧ attaches cls (hits cls p) ws ∧
      5764 + cost delta p ws ≤ (w.length : Int) :=
  wordTree catalogue w sup

theorem transfer (c : Nat)
    (bound : ∀ p ws, p ≠ [] → simple cls p → attaches cls (hits cls p) ws →
      (c : Int) ≤ cost delta p ws) :
    Almanac.LowerBoundAt 7 (5764 + c) := by
  intro w sup
  obtain ⟨p, ws, nonempty, nd, tree, h⟩ := reduction w sup
  have := bound p ws nonempty nd tree
  omega

end Seven

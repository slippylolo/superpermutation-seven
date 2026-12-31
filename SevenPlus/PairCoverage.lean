import SevenPlus.PairReduction
import SevenPlus.PairIDs
import SevenPlus.Certified

namespace Seven.Pairs
open Prefix Dense

theorem tipSuccess : tipCheck = true := by native_decide

theorem covered (h : Ends.Extrema w p f b t) (j : Ends.Bridge w p f b t m)
    (v : Valid w) (hi : 22 ≤ Ends.D w) :
    (∃ π z, PricedPlacement p m t π z) ∨
    (∃ π z, PricedPlacement (back t) (back m) (back p) π z) :=
  reduce tipSuccess successful h j v hi

end Seven.Pairs

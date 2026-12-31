import SoloAccepted
import SoloBounded
namespace Seven.SoloLoss
open ClassTree
theorem boundary (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (cost : 2 ≤ cycleCost w) (nn : 0 ≤ Micro.loss w)
    (above : 25 ≤ cycleCost w + 4*Micro.loss w ∨ 5 ≤ Micro.loss w) :
    26 ≤ cycleCost w + 4*Micro.loss w := by
  apply Classical.byContradiction; intro bad
  let d := (Micro.loss w).toNat
  have loss : Micro.loss w = d := by unfold d;omega
  have rng : inRange (cycleCost w) d := by unfold inRange;omega
  have ok := List.all_eq_true.mp walked d (List.mem_range.mpr (by have := rng.1;omega))
  obtain ⟨_,_,_,sh⟩ := configOfCheck q hi lb mem (by omega) d loss rng ok
  exact block data checkedPrices q hi mem sh
end Seven.SoloLoss

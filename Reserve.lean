import RareLimits
namespace Seven.Cost137
open ClassTree Cuts Cuts.Early.LossTest

theorem reserve (a : Account q w ks s l) (bad : Stamp w s) (mem : u ∈ ks) :
    3*s + openCost u ≤ 116 + 2*score u := by
  obtain ⟨b,t,e⟩ := List.append_of_mem mem
  have pm : ks.Perm (u::(b++t)) := by rw [e];exact List.perm_middle
  have h := (Losses137.sums (b++t) (fun x m=>a.cut.allGood x
      (pm.mem_iff.mpr (.tail _ m)))).1
  have coef (f : List V → Int) : total f ks = f u + total f (b++t) :=
    (Payment.permSum f pm).trans (total_cons ..)
  have charge := a.charges
  have value := a.gains
  rw [coef] at value charge
  have non := a.restLoss
  have d := a.loss
  unfold Stamp at bad
  dsimp only at bad
  have needed : 57 ≤ 3*cycleCost w + 8*Micro.loss w := by omega
  change (openCost u+1) + total Cuts.charge (b++t) = _ at charge
  change 3*s + openCost u ≤ 116 + 2*(4*earning u - (openCost u+1))
  omega
end Seven.Cost137

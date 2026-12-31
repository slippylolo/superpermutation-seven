import SevenPlus.ZeroSound
import SevenPlus.ZeroRun
import SevenPlus.LossCycles

namespace Seven.ZeroLoss
open ClassTree

theorem configCycle (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (np : cycleCost w ≠ 1) (d : Nat)
    (loss : Micro.loss w = d) (rng : SmallLoss.inRange (cycleCost w) d) :
    ∃ rs y p, SmallLoss.Shape w d rs y p ∧
      ((d=1 ∧ cycleCost w=6 ∧ p=Micro.five) ∨
       (d=2 ∧ (cycleCost w=11 ∨ cycleCost w=13) ∧ p ∈ Micro.prototypes)) := by
  obtain ⟨rs,y,p,h⟩ := SmallLoss.configCycle q hi lb mem np d loss rng
  refine ⟨rs,y,p,h,?_⟩
  rcases h.cases with ⟨rfl,_⟩ | known
  · exact (noZero data checked q hi mem h).elim
  · exact known

theorem configLoss (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (np : cycleCost w ≠ 1) (d : Nat)
    (loss : Micro.loss w = d) (rng : SmallLoss.inRange (cycleCost w) d) :
    (d=1 ∧ cycleCost w=6) ∨ (d=2 ∧ (cycleCost w=11 ∨ cycleCost w=13)) := by
  obtain ⟨_,_,_,_,t⟩ := configCycle q hi lb mem np d loss rng
  rcases t with ⟨a,b,_⟩|⟨a,b,_⟩
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩

theorem alternatives (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (np : cycleCost w ≠ 1)
    (pos : 0 ≤ Micro.loss w) (small : Micro.loss w ≤ 4) :
    (14 ≤ cycleCost w ∧ 25 ≤ cycleCost w + 4*Micro.loss w) ∨
    (Micro.loss w = 1 ∧ cycleCost w = 6) ∨
    (Micro.loss w = 2 ∧ (cycleCost w = 11 ∨ cycleCost w = 13)) := by
  by_cases large : 14 ≤ cycleCost w ∧ 25 ≤ cycleCost w + 4*Micro.loss w
  · exact .inl large
  · have t := configLoss q hi lb mem np (Micro.loss w).toNat (by omega)
      (by unfold SmallLoss.inRange; omega)
    omega

end Seven.ZeroLoss

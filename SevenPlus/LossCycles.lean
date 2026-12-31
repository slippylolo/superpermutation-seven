import SevenPlus.LossShape
import SevenPlus.LossRun

namespace Seven.SmallLoss
open ClassTree

theorem checked (d : Nat) (hd : d ≤ 4) : check d = true :=
  List.all_eq_true.mp results d (List.mem_range.mpr (by omega))

theorem lightCycle (w : List V) (sp : simple cls w) (two : 2 ≤ w.length)
    (low : Cuts.light w 2) (np : cycleCost w ≠ 1) (d : Nat)
    (loss : Micro.loss w = d) (rng : inRange (cycleCost w) d) :
    ∃ rs y p, Shape w d rs y p :=
  lightOfCheck (checked d rng.1) sp two low np loss rng

theorem configCycle (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (np : cycleCost w ≠ 1) (d : Nat)
    (loss : Micro.loss w = d) (rng : inRange (cycleCost w) d) :
    ∃ rs y p, Shape w d rs y p :=
  configOfCheck q hi lb mem np d loss rng (checked d rng.1)

theorem configClasses (q : Config) (hi : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (mem : w ∈ q.ws) (np : cycleCost w ≠ 1) (d : Nat)
    (loss : Micro.loss w = d) (rng : inRange (cycleCost w) d) :
    ∃ y p, (∀ c : K, hits cls w c ↔ c.val ∈ Micro.support y p) ∧
      ((d=0 ∧ (cycleCost w=23 ∨ cycleCost w=24) ∧ p ∈ zeroPatterns) ∨
       (d=1 ∧ cycleCost w=6 ∧ p=Micro.five) ∨
       (d=2 ∧ (cycleCost w=11 ∨ cycleCost w=13) ∧ p ∈ Micro.prototypes)) := by
  obtain ⟨rs,y,p,h⟩ := configCycle q hi lb mem np d loss rng
  exact ⟨y,p,h.hits_iff,h.cases⟩

end Seven.SmallLoss

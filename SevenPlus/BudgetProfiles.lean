import SevenPlus.ShortCycleGate
import SevenPlus.MicroCycleGate
namespace Seven.MicroGate
open ClassTree Prefix Reflection WholeGate

private theorem contribution (ws : Cuts.Strings)
    (ok : ∀ w ∈ ws, 0 ≤ cycleCost w ∧ Cuts.gain w ≤ 0) :
    0 ≤ Cuts.total cycleCost ws - 5*Cuts.total Cuts.gain ws ∧
    ∀ w ∈ ws, cycleCost w - 5*Cuts.gain w ≤ Cuts.total cycleCost ws - 5*Cuts.total Cuts.gain ws := by
  induction ws with
  | nil => simp [Cuts.total]
  | cons v vs ih =>
    obtain ⟨a,b⟩ := ok v (.head _)
    obtain ⟨c,d⟩ := ih (fun w m => ok w (.tail _ m))
    rw [Cuts.total_cons,Cuts.total_cons]
    refine ⟨by omega,?_⟩
    intro w hit
    rcases List.mem_cons.mp hit with rfl | mem
    · omega
    · have := d w mem; omega

theorem budgetProfiles (q : Config) (lim : q.cost ≤ 137) (lb : 137 ≤ Cuts.discounted q.p q.ws)
    (np : ∀ w ∈ q.ws, Cuts.gain w ≤ 0) (budget : attached q + 5*Reflection.loss q ≤ 24) :
    ∀ w ∈ q.ws, cycleCost w = 1 ∨ Micro.smallProfile w := by
  have eq := Payment.treeCost q.p q.ws
  have same : Cuts.total cycleCost q.ws = attached q := by
    change Payment.sum cycleCost q.ws = attached q
    unfold ClassTree.cost openCost attached at *
    omega
  have ok : ∀ v ∈ q.ws, 0 ≤ cycleCost v ∧ Cuts.gain v ≤ 0 := by
    intro v m
    obtain ⟨sp,n⟩ := Payment.cycleInfo _ _ q.tree v m
    have := (pureSize v sp n).1
    exact ⟨by omega,np v m⟩
  intro w mem
  by_cases pure : cycleCost w = 1
  · exact .inl pure
  right
  have a := ok w mem
  have b := (contribution _ ok).2 w mem
  rw [same] at b
  have lossEq : Micro.loss w = -Cuts.gain w := by unfold Micro.loss Cuts.gain Cuts.mass; omega
  unfold Reflection.loss at budget
  have := ZeroLoss.alternatives q lim lb mem pure (by omega) (by omega)
  unfold Micro.smallProfile
  omega

theorem scoreProfiles (h : Eligible q rs b) (hi : Prefix.score (terminal rs) ≤ 62) :
    ∀ w ∈ q.ws, cycleCost w = 1 ∨ Micro.smallProfile w := by
  obtain ⟨_,_,lim,lb,np,p⟩ := h
  have := bestScore rs
  have := p.exactScore
  exact budgetProfiles q (by omega) lb np (by omega)

theorem scoreCyclePass (h : Eligible q rs b) (hi : Prefix.score (terminal rs) ≤ 62)
    (fixed : Code.fixed c a) (check : cycleCheck c = true) :
    ∀ w ∈ q.ws, atMostOne cls a w →
      Payment.newValue (Dense.price c.p) w ≤ ((c.unit:Int)+c.excess)*cycleCost w :=
  cyclePass q (by simp [h.2.2.1]) h.2.2.2.1 (scoreProfiles h hi) fixed check

end Seven.MicroGate

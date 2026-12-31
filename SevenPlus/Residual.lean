import SevenPlus.IntervalBound
import SevenPlus.Pretests

namespace Seven.Reflection
open ClassTree Cuts

def NoPositive : Prop :=
  ∀ q : Config, q.minimal → tertiary q →
    q.cost = 137 → discounted q.p q.ws = 137 → ∀ w ∈ q.ws, gain w ≤ 0

theorem preliminaryOfLow
    (short : Early.Interval.ShortReduction)
    (arms : Early.Interval.NormalLongTests)
    (bridges : Early.Interval.BridgeTests)
    (pos : NoPositive) : Preliminary := by
  intro q mn third cap
  obtain ⟨ks,ss,ps,ac,h⟩ := treeLedger q.p q.ws q.nonempty q.distinct q.tree
  have low := Early.Interval.effective137 short arms bridges q h
  have high : discounted q.p q.ws ≤ q.cost := h.discount
  exact ⟨low,pos q mn third (by omega) (by omega)⟩

end Seven.Reflection

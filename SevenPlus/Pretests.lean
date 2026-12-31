import SevenPlus.SparseCases
import SevenPlus.Active
namespace Seven.Reflection
open Cuts

structure EarlyTests (q : Config) : Prop where
  low : discounted q.p q.ws ≤ 136 →
    ∀ ks ss ps ac, Ledger q.p q.ws ks ss ps ac → ¬ Early.obstruction ks ss q.ws ps
  dense : discounted q.p q.ws = 137 → ∀ w ∈ q.ws, 0 < gain w →
    Early.slack w ≤ 72 → 35 ≤ 137-cycleCost w+gain w → 25 ≤ Early.deficit w
  residual : discounted q.p q.ws = 137 → Early.sparse q → ∀ w ∈ q.ws, 0 < gain w →
    29 ≤ cycleCost w → cycleCost w ≤ 119 → ∀ ks, Partition q.p ks →
    total charge ks ≤ 109 → ¬ Early.sparseObstruction ks (total Early.reserve q.ws)

def InitialTests := ∀ q : Config, q.minimal → tertiary q → q.cost ≤ 137 → EarlyTests q

theorem preliminaryIfTested (tests : InitialTests) : Preliminary := by
  intro q mn third bound
  have check := tests q mn third bound
  obtain ⟨ks,ss,ps,ac,h⟩ := treeLedger q.p q.ws q.nonempty q.distinct q.tree
  have hmax : discounted q.p q.ws ≤ q.cost := h.discount
  have level : discounted q.p q.ws = 137 := by
    by_cases low : discounted q.p q.ws ≤ 136
    · exact False.elim (check.low low _ _ _ _ h (Early.alternatives h q.distinct q.tree low))
    · omega
  have sparse : Early.sparse q := by
    intro w mem pos
    obtain ⟨u,v⟩ := Early.range q bound mem
    exact check.dense level w mem pos u v
  refine ⟨by omega,?_⟩
  intro w m
  by_cases decline : gain w ≤ 0
  · exact decline
  have pos : 0 < gain w := by omega
  obtain ⟨lo,hi,cost,passive,surplus⟩ := Early.residual q bound h.kernel sparse m pos
  have hit := Early.sparseCases _ h.kernel.allGood cost passive surplus
  exact False.elim (check.residual level sparse w m pos lo hi _ h.kernel cost hit)

end Seven.Reflection

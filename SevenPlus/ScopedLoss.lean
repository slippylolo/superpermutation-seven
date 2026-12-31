import SevenPlus.BudgetProfiles
import SevenPlus.LossPrices
import SevenPlus.ScopeBridge

namespace Seven.Reflection
open ClassTree Prefix Beginnings.Scopes Cuts.Early.LossTest

def PaysSmall (c : Scope) : Prop :=
  ∀ q rs b, Eligible q rs b →
    (∀ w ∈ q.ws, cycleCost w = 1 ∨ Micro.smallProfile w) →
    ∀ f : Naming, Function.Injective f → (∀ a, f a < 7) →
      c.applies ((terminal rs).map (token f)) →
      ∃ z, Seven.Reflection.Pass z q b (terminal rs)
        ((terminal rs).take c.rows.length) ((terminal rs).drop c.rows.length)

def RemainingLosses : Prop :=
  ∀ q rs b, Eligible q rs b → 62 < Prefix.score (terminal rs) →
    24 < attached q + 5 * Reflection.loss q → SmallRules q ∧ LargeRules q

theorem dischargeProfile (rules : RemainingLosses) (paid : PaysSmall a) : Pays a := by
  intro q rs b h
  apply paid _ _ _ h
  by_cases high : Prefix.score (terminal rs) ≤ 62
  · exact MicroGate.scoreProfiles h high
  by_cases cheap : attached q + 5 * Reflection.loss q ≤ 24
  · exact MicroGate.budgetProfiles _ (by simp [h.2.2.1]) h.2.2.2.1 h.2.2.2.2.1 cheap
  obtain ⟨small,large⟩ := rules _ _ _ h (by omega) (by omega)
  exact eligibleProfiles h small large

end Seven.Reflection

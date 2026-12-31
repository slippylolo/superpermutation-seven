import SevenPlus.LossLedger
import SevenPlus.ZeroCycles
import SevenPlus.Active
namespace Seven.Cuts.Early.LossTest

def SmallRules (q : Config) :=
  ∀ w ks s ell, Account q w ks s ell → Micro.loss w ≤ 4 →
    14 ≤ cycleCost w → 25 ≤ cycleCost w + 4*Micro.loss w →
    total charge ks ≤ 124 → 7+s+4*ell ≤ total score ks →
    ¬ sparse124 ks (s+4*ell)

def LargeRules (q : Config) :=
  ∀ w ks s ell, Account q w ks s ell → 5 ≤ Micro.loss w → cycleCost w ≤ 62 →
    35 ≤ total earning ks → 3+(cycleCost w-1)+s ≤ total score ks →
    ¬ highObstruction ks (s+cycleCost w-1)

theorem Account.large (a : Account q w ks s ell) (large : 5 ≤ Micro.loss w) :
    2 ≤ cycleCost w ∧ cycleCost w ≤ 62 ∧ 35 ≤ total earning ks ∧
    3+(cycleCost w-1)+s ≤ total score ks ∧ highObstruction ks (s+cycleCost w-1) := by
  have := a.costBound
  have := a.cost
  have := a.restLoss
  have := a.restCost
  have := a.gains
  have := a.scores
  have := a.charges
  exact ⟨by omega,by omega,by omega,by omega,
    highCases a.cut q.distinct (by omega) (by omega) (by omega) (by omega)⟩

theorem Account.sparse (a : Account q w ks s ell)
    (wide : 14 ≤ cycleCost w) (heavy : 25 ≤ cycleCost w + 4*Micro.loss w) :
    total charge ks ≤ 124 ∧ 7+s+4*ell ≤ total score ks ∧ sparse124 ks (s+4*ell) := by
  have := a.restLoss
  have := a.restCost
  have := a.scores
  have := a.charges
  exact ⟨by omega,by omega,smallCases ks a.cut.allGood (by omega) (by omega) (by omega)⟩

theorem profiles (q : Config) (lim : q.cost ≤ 137) (lb : 137 ≤ discounted q.p q.ws)
    (np : ∀ w ∈ q.ws, gain w ≤ 0) (small : SmallRules q) (large : LargeRules q) :
    ∀ w ∈ q.ws, cycleCost w = 1 ∨ Micro.smallProfile w := by
  intro w mem
  by_cases line : cycleCost w = 1
  · exact .inl line
  obtain ⟨ks,s,ell,a⟩ := account q lim lb np mem line
  by_cases high : 5 ≤ Micro.loss w
  · obtain ⟨_,n,g,x,hit⟩ := a.large high
    exact (large _ _ _ _ a high n g x hit).elim
  have lo : Micro.loss w ≤ 4 := by omega
  rcases ZeroLoss.alternatives q lim lb mem line a.loss lo with ⟨wide,heavy⟩|known
  · obtain ⟨cost,score,hit⟩ := a.sparse wide heavy
    exact (small _ _ _ _ a lo wide heavy cost score hit).elim
  · right; unfold Micro.smallProfile;omega

theorem eligibleProfiles (h : Reflection.Eligible q rs b)
    (small : SmallRules q) (large : LargeRules q) :
    ∀ w ∈ q.ws, cycleCost w = 1 ∨ Micro.smallProfile w :=
  profiles q (by simp [h.2.2.1]) h.2.2.2.1 h.2.2.2.2.1 small large

end Seven.Cuts.Early.LossTest

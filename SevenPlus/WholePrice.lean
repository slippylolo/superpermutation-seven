import SevenPlus.DiscountPay
namespace Seven.Cuts.Early.Whole

def excludes (fix : Strings) (t : Nat) (s B : Int) :=
  ∃ p U M eps, test p fix U M eps ∧ U*B < lhs p fix U M eps t s

theorem reject (q : Config) (h : Ledger q.p q.ws ks ss ps as)
    (low : discounted q.p q.ws ≤ B)
    (pass : excludes fix (ks++ss).length (total cycleCost ps) B) :
    ¬ selection (ks++ss) ps fix := by
  intro sel
  obtain ⟨p,U,M,eps,ok,strict⟩ := pass
  have le := bound q h sel ok
  have top := Int.mul_le_mul_of_nonneg_left low ok.scale
  omega

theorem rejectSingle (q : Config) (h : Ledger q.p q.ws ks ss ps as)
    (low : discounted q.p q.ws ≤ B)
    (pass : excludes [u] (ks++ss).length (total cycleCost ps) B) :
    ¬ singleTest (ks++ss) (total cycleCost ps) u :=
  fun yes => reject q h low pass (singleSelect q h yes.1)

theorem rejectPair (q : Config) (h : Ledger q.p q.ws ks ss ps as)
    (low : discounted q.p q.ws ≤ B)
    (pass : excludes [u,v] (ks++ss).length (total cycleCost ps) B) :
    ¬ pairTest ks ss q.ws (total cycleCost ps) u v :=
  fun yes => reject q h low pass (pairSelect q h yes.1)

theorem lowIfPriced (q : Config) (h : Ledger q.p q.ws ks ss ps as)
    (low : discounted q.p q.ws ≤ 136)
    (single : ∀ u, singleTest (ks++ss) (total cycleCost ps) u →
      excludes [u] (ks++ss).length (total cycleCost ps) 136)
    (pair : ∀ u v, pairTest ks ss q.ws (total cycleCost ps) u v →
      excludes [u,v] (ks++ss).length (total cycleCost ps) 136)
    (long : ∀ u, ¬ longTest (ks++ss) u)
    (bare : q.ws = [] → ss = [] → 2 ≤ ks.length →
      ∀ u ∈ ks, openCost u = 16 → score u ≠ 3) :
    ¬ obstruction ks ss q.ws ps := by
  rintro (⟨u,a⟩|⟨u,a⟩|⟨u,v,a⟩|⟨w,s,k,u,m,c,g⟩)
  · exact long u a
  · exact rejectSingle q h low (single u a) a
  · exact rejectPair q h low (pair u v a) a
  · exact bare w s k u m c g

end Seven.Cuts.Early.Whole

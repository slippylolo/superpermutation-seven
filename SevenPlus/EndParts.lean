import SevenPlus.EndPayment
import SevenPlus.Label210
namespace Seven.Reflection
open Prefix Beginnings.Tip210

def Heavy210Paid : Prop :=
  ∀ q rs b, Eligible q rs b → units (terminal rs) ≤ 30 → ∀ f : Naming,
    Function.Injective f → (∀ i, f i < 7) → (terminal rs).map (token f) = tip →
    (∃ l s t ts, b = l ++ [s] ∧ terminal rs = t::ts ∧ seam s t = 3) →
    ∃ p U eps x, EndPass q b (terminal rs) p U eps x

def Leaf210Paid (lab : Label) : Prop :=
  ∀ q rs b, Eligible q rs b → units (terminal rs) ≤ 30 → ∀ f : Naming,
    Function.Injective f → (∀ i, f i < 7) → (terminal rs).map (token f) = tip →
    ∀ l prior, b = l ++ prior → lab.prior = prior.map (token f) →
      lab.cost = units (prior ++ terminal rs) →
      lab.offset = score (prior ++ terminal rs) - score (terminal rs) →
      ∃ p U eps x, EndPass q l (prior ++ terminal rs) p U eps x

def ShortPrices : Prop :=
  (∀ label ∈ (Beginnings.Short.candidates 30), label ≠ tip → EndPaid label) ∧
  Heavy210Paid ∧ (∀ lab ∈ labels, Leaf210Paid lab)

theorem paidIfSplit (prices : ShortPrices) :
    ∀ label ∈ (Beginnings.Short.candidates 30), EndPaid label := by
  intro label mem
  by_cases isTip : label = tip
  · subst label
    intro q rs b h short f inj small e
    have profile := h.2.2.2.2.2
    rcases Short210.classified profile h.1 f inj e with heavy|⟨l,prior,lab,parts,hit,name,sz,off⟩
    · obtain ⟨p,U,eps,x,pass⟩ := prices.2.1 q rs b h short f inj small e heavy
      exact ⟨b,terminal rs,p,U,eps,x,profile.split,⟨[],rfl⟩,pass⟩
    · obtain ⟨p,U,eps,x,pass⟩ := prices.2.2 lab hit q rs b h short f inj small e l prior parts name sz off
      have fix : rs = l ++ (prior ++ terminal rs) := by
        calc rs = b ++ terminal rs := profile.split
             _ = _ := by rw [parts,List.append_assoc]
      exact ⟨l,prior ++ terminal rs,p,U,eps,x,fix,⟨prior,rfl⟩,pass⟩
  · exact prices.1 label mem isTip

theorem longIfSplit (prices : ShortPrices) : LongEnds :=
  longIfPaid (paidIfSplit prices)

end Seven.Reflection

import SevenPlus.Residual
import SevenPlus.ScopedLoss
import SevenPlus.Physical
import SevenPlus.Counting

namespace Seven.Remaining
open ClassTree Prefix Reflection Beginnings.Scopes
open Cuts.Early.Interval (ShortReduction NormalLongTests BridgeTests effective137 lower5901)

def Four (q : Config) : Prop :=
  ∀ w ∈ q.ws, cycleCost w = 1 ∨ Micro.smallProfile w

def Positive : Prop :=
  ∃ q : Config, q.minimal ∧ tertiary q ∧ q.cost = 137 ∧
    Cuts.discounted q.p q.ws = 137 ∧ ∃ w ∈ q.ws, 0 < Cuts.gain w

def Large : Prop :=
  ∃ q rs b, Eligible q rs b ∧ 31 ≤ units (terminal rs) ∧
    62 < score (terminal rs) ∧ 24 < attached q + 5*Reflection.loss q ∧ ¬ Four q

def Unpaid (done : Scope → Prop) : Prop :=
  ∃ q rs b, Eligible q rs b ∧ Four q ∧ 31 ≤ units (terminal rs) ∧
    ∃ a ∈ obligations Beginnings.retained job, ¬ done a ∧ ¬ PaysSmall a ∧
      ∃ f : Naming, Function.Injective f ∧ (∀ i, f i < 7) ∧
        a.applies ((terminal rs).map (token f))

theorem fromShort (sh : ShortReduction) (ar : NormalLongTests) (br : BridgeTests)
    (ends : LongEnds) (covers : report Beginnings.retained job = ⟨161706,1564281,true⟩)
    (done : Scope → Prop)
    (paid : ∀ a ∈ obligations Beginnings.retained job, done a → PaysSmall a)
    (w : W) (hw : Almanac.IsSuperpermutation 7 w) (short : w.length < 5902) :
    w.length = 5901 ∧ (Positive ∨ Large ∨ Unpaid done) := by
  have lb := lower5901 sh ar br w hw
  refine ⟨by omega,?_⟩
  obtain ⟨x,m,t,c,orient⟩ := orientedWord w hw short
  obtain ⟨ks,ss,ps,ac,h⟩ := Cuts.treeLedger x.p x.ws x.nonempty x.distinct x.tree
  have low := effective137 sh ar br x h
  have high : Cuts.discounted x.p x.ws ≤ x.cost := h.discount
  by_cases gain : ∃ v ∈ x.ws, 0 < Cuts.gain v
  · exact .inl ⟨x,m,t,by omega,by omega,gain⟩
  have non : ∀ v ∈ x.ws, Cuts.gain v ≤ 0 := by
    intro v hv
    apply Int.le_of_not_gt
    exact fun hi => gain ⟨v,hv,hi⟩
  obtain ⟨q,rs,b,_,mn,third,cost,disc,np,prof⟩ := orient low non
  have ok : Eligible q rs b := ⟨mn,third,cost,disc,np,prof⟩
  have long := ends q rs b ok
  by_cases four : Four q
  · obtain ⟨a,ha,f,inj,small,fit⟩ := prof.pricedCase mn long Beginnings.retained
        Beginnings.guarded job Beginnings.holds covers
    have reject : ¬ PaysSmall a := by
      intro pass
      obtain ⟨z,p⟩ := pass q rs b ok four f inj small fit
      exact prof.reject _ _ (List.take_append_drop _ _).symm z p
    exact .inr (.inr ⟨q,rs,b,ok,four,long,a,ha,fun h => reject (paid a ha h),
      reject,f,inj,small,fit⟩)
  have tall : 62 < score (terminal rs) := by
    apply Classical.byContradiction
    intro small
    exact four (MicroGate.scoreProfiles ok (by omega))
  have budget : 24 < attached q + 5*Reflection.loss q := by
    apply Classical.byContradiction
    intro small
    exact four (MicroGate.budgetProfiles q (by omega) disc np (by omega))
  exact .inr (.inl ⟨q,rs,b,ok,long,tall,budget,four⟩)
end Seven.Remaining

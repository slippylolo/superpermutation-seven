import SevenPlus.ForestSound
import SevenPlus.Fives
import SevenPlus.Active

namespace Seven.Reflection
open Prefix Beginnings.Scopes

def Pays (c : Scope) : Prop :=
  ∀ q rs b, Eligible q rs b → ∀ f : Naming,
    Function.Injective f → (∀ a, f a < 7) → c.applies ((terminal rs).map (token f)) →
    ∃ z, Pass z q b (terminal rs)
      ((terminal rs).take c.rows.length) ((terminal rs).drop c.rows.length)

theorem Profile.pricedCase (h : Profile x rs b) (mn : x.minimal)
    (long : 31 ≤ units (terminal rs)) (keep extra : Beginnings.Choice) (job : Program)
    (selection : Beginnings.survey keep extra = ⟨161706,61087,true⟩)
    (trees : report keep job = ⟨161706,n,true⟩) :
    ∃ a ∈ obligations keep job,
      ∃ f : Naming, Function.Injective f ∧ (∀ i, f i < 7) ∧
        a.applies ((terminal rs).map (token f)) := by
  obtain ⟨f,inj,small,t,z,eq,sz,tr,w,c⟩ := h.traceFives mn long
  have g : ∀ u : List Beginnings.Row, u.IsPrefix (Beginnings.fixed::t) →
      Beginnings.guard u = true := by
    simpa only [←eq] using h.prefixGuard mn f inj
  obtain ⟨a,ha,fit⟩ := (captures keep extra job n selection trees).2
    t z (by omega) tr w c g
  exact ⟨a,ha,f,inj,small,by rw [eq];exact fit⟩

theorem priceObligations (keep extra : Beginnings.Choice) (job : Program)
    (selection : Beginnings.survey keep extra = ⟨161706,61087,true⟩)
    (trees : report keep job = ⟨161706,n,true⟩) :
    (obligations keep job).length = n ∧
      (Preliminary → LongEnds → (∀ a ∈ obligations keep job, Pays a) →
        Almanac.LowerBoundAt 7 5902) := by
  refine ⟨(captures keep extra job n selection trees).1,?_⟩
  intro pre ends paid w perm
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨q,rs,b,m,t,c,d,g,h,avoid⟩ := uncovered w perm short pre
  have ok : Eligible q rs b := ⟨m,t,c,d,g,h⟩
  obtain ⟨a,ha,f,inj,low,fit⟩ := h.pricedCase m (ends q rs b ok) keep extra job selection trees
  obtain ⟨z,pass⟩ := paid a ha q rs b ok f inj low fit
  exact avoid _ _ (List.take_append_drop _ _).symm z pass

end Seven.Reflection

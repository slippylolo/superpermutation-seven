import SevenPlus.Shortlist
import SevenPlus.SummitArms
import SevenPlus.TerminalGuard
namespace Seven.Reflection
open Prefix

def Listed (keep : Beginnings.Choice) (rs : List Row) :=
  ∃ f : Naming, Function.Injective f ∧ (∀ a, f a < 7) ∧
    ((terminal rs).take 20).map (token f) ∈ Beginnings.shortlist keep

theorem Profile.listed (h : Profile x rs b) (hm : x.minimal)
    (long : 31 ≤ units (terminal rs)) (keep extra : Beginnings.Choice)
    (check : Beginnings.survey keep extra = ⟨161706,n,true⟩) :
    Listed keep rs := by
  obtain ⟨f,inj,small,t,z,eq,sz,tr,w,c⟩ := h.trace long
  refine ⟨f,inj,small,?_⟩
  rw [List.map_take,eq]
  apply (Beginnings.shortlisted keep extra n check).2.2 t z (by omega) tr w c
  simpa only [←eq] using h.prefixGuard hm f inj

def Preliminary :=
  ∀ q : Config, q.minimal → tertiary q → q.cost ≤ 137 →
    137 ≤ Cuts.discounted q.p q.ws ∧ (∀ v ∈ q.ws, Cuts.gain v ≤ 0)

def Eligible (q : Config) (rs b : List Row) :=
  q.minimal ∧ tertiary q ∧ q.cost = 137 ∧
    137 ≤ Cuts.discounted q.p q.ws ∧ (∀ v ∈ q.ws, Cuts.gain v ≤ 0) ∧ Profile q rs b

def LongEnds := ∀ q rs b, Eligible q rs b → 31 ≤ units (terminal rs)

def Covered (keep : Beginnings.Choice) :=
  ∀ q rs b, Eligible q rs b → Listed keep rs →
    ∃ a e z, terminal rs = a ++ e ∧ Pass z q b (terminal rs) a e

theorem remaining (w : W) (perm : Almanac.IsSuperpermutation 7 w)
    (short : w.length < 5902) (pre : Preliminary) (ends : LongEnds)
    (keep extra : Beginnings.Choice)
    (check : Beginnings.survey keep extra = ⟨161706,n,true⟩) :
    ∃ q rs b, Eligible q rs b ∧ Listed keep rs ∧
      ∀ a e, terminal rs = a ++ e → ∀ z, ¬ Pass z q b (terminal rs) a e := by
  obtain ⟨q,rs,b,m,t,c,d,g,h,avoid⟩ := uncovered w perm short pre
  have ok : Eligible q rs b := ⟨m,t,c,d,g,h⟩
  exact ⟨q,rs,b,ok,h.listed m (ends q rs b ok) keep extra check,avoid⟩

theorem conditionalLower (keep extra : Beginnings.Choice)
    (check : Beginnings.survey keep extra = ⟨161706,n,true⟩)
    (pre : Preliminary) (ends : LongEnds) (paid : Covered keep) :
    Almanac.LowerBoundAt 7 5902 := by
  intro w perm
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨q,rs,b,ok,listed,no⟩ := remaining w perm short pre ends keep extra check
  obtain ⟨a,e,z,eq,test⟩ := paid q rs b ok listed
  exact no a e eq z test

end Seven.Reflection

import SevenPlus.StopCost
import SevenPlus.StopScan

namespace Seven.StopGate
open ClassTree Prefix Reflection EndNames Beginnings.Scopes

def check (d : EndNames.Code) :=
  fits d false [] d.label && decide (height d.label ≤ 58) && checked d

theorem excluded (d : EndNames.Code) (ok : check d = true)
    (h : Eligible q rs b) (f : Naming) (inj : Function.Injective f) (sm : ∀ i, f i < 7)
    (named : (terminal rs).map (token f) = d.label) : False := by
  obtain ⟨P,eq⟩ := permutation f inj sm
  have nn : names (move P (terminal rs)) = d.label := by rw [names_move P _ eq,named]
  simp only [check,checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨fit,high⟩,gate,valid⟩ := ok
  have law : lawful (move P (terminal rs)) :=
    lawful_move P _ (suffix_law h.2.2.2.2.2.allowed ⟨b,h.2.2.2.2.2.split.symm⟩)
  rw [←nn,height_named _ law,score_move] at high
  rw [←nn] at fit
  have ctx := boundedContext d h high P b [] (by simp) fit (by simp)
  have price := boundedPass d P h high ctx gate (EndCost.valid_ok d valid)
  exact h.2.2.2.2.2.endReject h.2.2.2.2.2.split price

def cover (ds : List EndNames.Code) := StopScan.covered (ds.map EndNames.Code.label)

theorem sound (ds : List EndNames.Code) (ok : ds.all check = true) (cov : cover ds = true) :
    ∀ a ∈ obligations Beginnings.retained job, a.kind = .stop → PaysSmall a := by
  intro a mem kind q rs b h _ f inj sm fit
  obtain ⟨d,hd,he⟩ := List.mem_map.mp (StopScan.covered_ok cov a mem kind)
  have same : a.rows = (terminal rs).map (token f) := by
    simpa [kind] using fit.2
  exact (excluded d (List.all_eq_true.mp ok _ hd) h f inj sm (he.trans same).symm).elim

end Seven.StopGate

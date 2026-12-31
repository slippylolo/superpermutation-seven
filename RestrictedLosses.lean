import Checked
import SevenPlus.ScopedLoss

namespace Seven.Losses137
open Cuts Cuts.Early.LossTest ClassTree

def bounds (c d k : Int) :=
  3*c+8*d ≤ 174 ∧ 2*c+5*d+4*k ≤ 126 ∧ 3*c+7*d+12*k ≤ 204

theorem single (s : List V) (h : good s) :
    8*earning s ≤ 3*charge s ∧ 5*earning s + 4 ≤ 2*charge s ∧
    7*earning s + 12 ≤ 3*charge s := by
  obtain ⟨rs,e,v,c⟩ := Dense.packGood h
  have a := allRows 8 43 43 (by decide) fortyThree rs v
  have b := allRows 5 27 23 (by decide) twentySeven rs v
  have d := allRows 7 38 26 (by decide) thirtyEight rs v
  rw [e] at a b d
  unfold earning charge
  omega

theorem sums (ks : Strings) (h : ∀ s ∈ ks, good s) :
    8*total earning ks ≤ 3*total charge ks ∧
    5*total earning ks + 4*(ks.length:Int) ≤ 2*total charge ks ∧
    7*total earning ks + 12*(ks.length:Int) ≤ 3*total charge ks := by
  induction ks with
  | nil => simp [total]
  | cons x xs ih =>
    have := single x (h x (.head _))
    have := ih (fun s m => h s (.tail _ m))
    simp only [total_cons,List.length_cons]
    omega

theorem profile (a : Account q w ks s ell) :
    bounds (cycleCost w+s) (Micro.loss w+ell) ks.length := by
  have := sums ks a.cut.allGood
  have := a.gains
  have := a.charges
  unfold bounds
  omega

theorem totals (a : Account q w ks s ell) :
    Reflection.attached q = cycleCost w+s ∧ Reflection.loss q = Micro.loss w+ell := by
  have eq := Payment.treeCost q.p q.ws
  have same : total cycleCost q.ws = Reflection.attached q := by
    change Payment.sum cycleCost q.ws = Reflection.attached q
    unfold ClassTree.cost openCost Reflection.attached at *
    omega
  obtain ⟨rest,perm,cost,gains⟩ := a.other
  have count (f : List V → Int) : total f q.ws = f w + total f rest :=
    (Payment.permSum f perm).trans (total_cons f w rest)
  rw [←same,count,cost]
  unfold Reflection.loss
  rw [count,gains]
  unfold Micro.loss gain mass
  omega

def Residual : Prop :=
  ∀ q rs b, Reflection.Eligible q rs b → 62 < Prefix.score (Prefix.terminal rs) →
    24 < Reflection.attached q + 5*Reflection.loss q →
    (∃ ks, Partition q.p ks ∧ bounds (Reflection.attached q) (Reflection.loss q) ks.length) →
    SmallRules q ∧ LargeRules q

theorem feasible (a : Account q w ks s ell) :
    ∃ ks, Partition q.p ks ∧ bounds (Reflection.attached q) (Reflection.loss q) ks.length := by
  obtain ⟨x,y⟩ := totals a
  exact ⟨ks,a.cut,by rw [x,y];exact profile a⟩

theorem sufficient (r : Residual) : Reflection.RemainingLosses := by
  intro q rs b eligible high expensive
  by_cases ok : ∃ ks, Partition q.p ks ∧ bounds (Reflection.attached q) (Reflection.loss q) ks.length
  · exact r q rs b eligible high expensive ok
  · constructor
    · intro w ks s ell a
      exact (ok (feasible a)).elim
    · intro w ks s ell a
      exact (ok (feasible a)).elim
end Seven.Losses137

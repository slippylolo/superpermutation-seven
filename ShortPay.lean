import RestrictedLosses
import SevenPlus.WholePass

namespace Seven.Losses137
open Cuts Cuts.Early Cuts.Early.LossTest ClassTree
set_option maxHeartbeats 900000

theorem closing (sp : simple cls w) (sz : 2 ≤ w.length) (np : cycleCost w ≠ 1)
    (ok : MovePrice.Test p a U M eps) (scale : 0 ≤ U) (cap : M ≤ U)
    (one : atMostOne cls a w) :
    Payment.newValue p w ≤ U*(cycleCost w-1)+M := by
  obtain ⟨ss,h⟩ := cyclePartition w sp sz np
  have b := Payment.pieces p a w ss U M cap ok.2.1 one h.nonempty h.perm h.allGood
  have c := h.cost
  change cycleCost w = Payment.sum charge ss + _ + _ at c
  have : 0 ≤ surcharge w := by unfold surcharge; split <;> omega
  have := Int.mul_le_mul_of_nonneg_left (show Payment.sum charge ss ≤ cycleCost w by omega) scale
  simp only [Int.mul_sub,Int.mul_one,Payment.newValue]
  omega

theorem selectKernel (q : Config) (part : Partition q.p ks) (re : ks.Perm (fix++rest)) :
    Whole.selection ks q.ws fix := by
  have one := (Payment.rerootBound (fun _ => 0) q.p q.ws q.tree q.p q.ws (.refl _)).2
  have f : Whole.Focus q ks q.ws q.p ks [] :=
    ⟨by simp,by simp,by rw [part.flatten],q.distinct,by simpa using one⟩
  exact f.select re

theorem shortReject (a : Account q w ks s ell) (re : ks.Perm (fix++rest))
    (test : MovePrice.Test p fix.flatten U M eps) (pos : 0 ≤ U)
    (cap : M ≤ U) (fee : 0 ≤ eps)
    (strict : 137*U < U*(total openCost fix + (ks.length:Int)) + Payment.full p -
       ((ks.length:Int)-(fix.length:Int)+1)*M-s*eps) : False := by
  obtain ⟨other,perm,one⟩ := selectKernel q a.cut re
  obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree w a.mem
  have credit := closing sp sz (by have := a.cost; omega) test pos cap
    (one w (List.mem_append_right _ a.mem))
  apply a.reject (fixed:=fix) (other:=other) (p:=p) (U:=U) (M:=M) (eps:=eps)
    (R:=total openCost fix) (A:=0)
  refine ⟨perm,?_,?_,?_,?_⟩
  · change Payment.sum (Payment.value p) fix ≤ _
    rw [←Payment.valueFlat]
    rw [Payment.zeroValue _ _ test.1];simp
  · intro v mv
    exact test.2.1 v (a.cut.allGood v (perm.mem_iff.mpr (List.mem_append_right _ mv)))
      (one _ (List.mem_append_left _ mv))
  · intro xs e v mv _ _
    have vv := e.mem_iff.mpr (.tail _ mv)
    obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree v vv
    exact Payment.attachedTest _ _ _ _ _ _ pos cap fee test.2.1 test.2.2
      (one _ (List.mem_append_right _ vv)) sp sz
  · have n := perm.length_eq
    rw [List.length_append] at n
    rw [show (ks.length:Int)-(fix.length:Int)+1=(other.length:Int)+1 by omega,Int.add_mul] at strict
    simp only [Int.mul_sub,Int.mul_add,Int.mul_one] at *
    omega
end Seven.Losses137

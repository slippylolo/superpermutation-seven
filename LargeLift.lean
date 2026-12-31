import ShortRules
namespace Seven.HighLoss
open MovePrice ClassTree Reflection
variable {a : List V} {p : K → Nat} {U M eps : Int}
def undoPrice (x : V) (r : Bool) (p : K → Nat) :=
  Rename.pull (Rename.normalize x).symm (if r then reflected p else p)

theorem undoFull (x : V) (r : Bool) (p : K → Nat) :
    Payment.full (undoPrice x r p) = Payment.full p := by
  cases r <;> simp [undoPrice, Rename.full_map, full_flip]

theorem pullOK (P : Rename.Perm) (h : Test p (a.map (Rename.state P)) U M eps) :
    Test (Rename.pull P p) a U M eps := by
  refine ⟨?_,?_,?_⟩
  · intro c hc
    apply h.1
    unfold hits
    rw [Rename.classes_map]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  · intro s good one
    have := h.2.1 _ ((Rename.good_map P s).mpr good) (Rename.one_map P one)
    simpa [Rename.value_map] using this
  · intro s sm size cost one
    have := h.2.2 _ ((Rename.simple_map P s).mpr sm) (by simp [size])
      (by simp [cost]) (Rename.one_map P one)
    simpa [Rename.newValue_map] using this

theorem backOK (x : V) (r : Bool) (h : Test p (a.map (trans x r)) U M eps) :
    Test (undoPrice x r p) a U M eps := by
  let P := (Rename.normalize x).symm
  cases r with
  | false => exact pullOK P h
  | true =>
    have he : Test p (flip (a.map (Rename.state P))) U M eps := by
      apply h.replace
      intro c
      simp [hits,Reflection.flip,List.map_map,Function.comp_def,MovePrice.trans,P]
    exact pullOK P (transport_flip he)

end Seven.HighLoss
namespace Seven.HighLoss
open Cuts Cuts.Early Cuts.Early.LossTest ClassTree Losses137
theorem paidReject (a : Account q w ks s ell) (re : ks.Perm (fix++rest))
    (test : MovePrice.Test p fix.flatten U M eps) (pos : 0 ≤ U)
    (cap : M ≤ U) (fee : 0 ≤ eps)
    (chargeCap : atMostOne cls fix.flatten w → Payment.newValue p w ≤ U*(cycleCost w-1)+B)
    (strict : 137*U < U*(total openCost fix + (ks.length:Int)) + Payment.full p -
       ((ks.length:Int)-(fix.length:Int))*M-B-s*eps) : False := by
  obtain ⟨other,perm,one⟩ := selectKernel q a.cut re
  have credit := chargeCap (one w (List.mem_append_right _ a.mem))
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
    rw [show (ks.length:Int)-(fix.length:Int)=other.length by omega] at strict
    simp only [Int.mul_sub,Int.mul_add,Int.mul_one] at *
    omega
end Seven.HighLoss

import NearGate
import ShortPay
namespace Seven.NearTri
open Cuts Cuts.Early.Interval Cuts.Early.Whole Cuts.Early.LossTest ClassTree
set_option maxHeartbeats 1000000

theorem demand (ct : Account q w ks s ell)
    (mem : u ∈ ks) (count : 3 ≤ ks.length)
    (sub : within a u) (ok : Prices p a U M) (pay : credit p U M t w) :
    target p U M 2 0 ≤ Payment.value p u - U*openCost u + t := by
  obtain ⟨l,r,e⟩ := List.append_of_mem mem
  have re : ks.Perm ([u]++(l++r)) := by rw [e];exact List.perm_middle
  obtain ⟨other,perm,one⟩ := Losses137.selectKernel q ct.cut re
  have each : ∀ x ∈ other++q.ws, atMostOne cls a x := by
    intro x m i j hi si hj sj
    have only := one x m
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at only
    exact only i j (sub _ hi) si (sub _ hj) sj
  unfold credit at pay
  apply Int.le_of_not_gt
  intro strict
  apply ct.reject (fixed:=[u]) (other:=other) (p:=p) (U:=U) (M:=M) (eps:=0)
    (R:=openCost u) (A:=Payment.value p u)
  refine ⟨perm,by simp [total],?_,?_,?_⟩
  · intro v mv
    exact ok.test.2.1 v (ct.cut.allGood v (perm.mem_iff.mpr (List.mem_append_right _ mv)))
      (each _ (List.mem_append_left _ mv))
  · intro xs eq v mv _ _
    have vv := eq.mem_iff.mpr (.tail _ mv)
    obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree v vv
    exact Payment.attachedTest _ _ _ _ _ _ ok.scale ok.limit (by omega) ok.test.2.1 ok.test.2.2
      (each _ (List.mem_append_right _ vv)) sp sz
  · have n := perm.length_eq
    change ks.length = other.length + 1 at n
    have := ok.limit
    have le := Int.mul_le_mul_of_nonneg_right (show 2 ≤ (other.length:Int) by omega)
      (show 0 ≤ U-M by omega)
    rw [Int.mul_sub (other.length:Int),Int.mul_comm (other.length:Int) U] at le
    rw [show (ks.length:Int)=(other.length:Int)+1 by omega]
    simp only [target,Int.mul_sub,Int.mul_add,Int.mul_zero,Int.mul_one] at *
    omega

open Prefix Dense Reflection
def Required (cw : List V) (z : List Row) :=
  ∀ p a U M t, within a (states z) → Prices p a U M → credit p U M t cw →
    target p U M 2 0 ≤ Cuts.Early.Interval.surplus p U z + t

theorem required (ct : Account q cw ks s ell) (light : Cuts.light cw 2) (large : Applies cw)
    (mem : u ∈ ks) (count : 3 ≤ ks.length) (v : Dense.Valid w) (repr : states w = u)
    (cost : openCost u = w.length) (dir : z=w ∨ z=Dense.back w) : ∃ x, Qual x ∧ atMostOne cls (states z) x ∧ Required x z := by
  obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree cw ct.mem
  have ok : Qual cw := ⟨sp,sz,light,large,ct.loss,by
    have hh := (Losses137.profile ct).2.2
    have := ct.loss
    have := ct.restLoss
    have := ct.restCost
    omega⟩
  obtain ⟨l,r,e⟩ := List.append_of_mem mem
  have re : ks.Perm ([u]++(l++r)) := by rw [e];exact List.perm_middle
  obtain ⟨_,_,one⟩ := Losses137.selectKernel q ct.cut re
  have only := one cw (List.mem_append_right _ ct.mem)
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at only
  rcases dir with E|E
  · refine ⟨cw,ok,by rwa [E,repr],?_⟩
    intro p a U M t sub ok plus
    rw [E,repr] at sub
    simpa [E,Cuts.Early.Interval.surplus,repr,cost] using demand ct mem count sub ok plus
  · refine ⟨flip cw,ok.rev,?_,?_⟩
    · rw [E,Dense.states_back v.sizes,repr]
      exact MovePrice.one_flip only
    intro p a U M t sub ok plus
    rw [E,Dense.states_back v.sizes,repr] at sub
    change within a (flip u) at sub
    have backSub : within (flip a) u := by
      intro i hi
      have t := sub _ ((hit_flip _ _).mp hi)
      simpa [hit_flip] using t
    have backTest : Prices (MovePrice.reflected p) (flip a) U M := by
      refine ⟨ok.scale,ok.limit,MovePrice.transport_flip ?_⟩
      exact ok.test.replace (by simp [hit_flip])
    have cp : credit (MovePrice.reflected p) U M t cw := by
      simpa [credit, MovePrice.newValue_flip] using plus
    have paid := demand ct mem count backSub backTest cp
    rw [target,MovePrice.full_flip,MovePrice.value_flip,cost] at paid
    rw [E,Cuts.Early.Interval.surplus,Dense.states_back v.sizes,repr,Dense.back_length]
    exact paid
end Seven.NearTri

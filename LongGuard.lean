import Guard
import SevenPlus.RejectLong

namespace Seven.PositiveBridge
open ClassTree Prefix Cuts Cuts.Early Cuts.Early.Whole Cuts.Early.Interval Reflection

def room (n : Nat) (U M : Int) := if n=1 then M-U+1 else 1

def protectedArms (n : Nat) (b a e : List Row) :=
  ∃ p U M, Prices p (states a) U M ∧
    Interval.surplus p U b + Interval.surplus p U e < target p U M 2 a.length ∧
    guards (states a) p U (room n U M)

def protectedBridge (n : Nat) (l m r : List Row) :=
  ∃ p U M, Prices p (states l ++ states r) U M ∧
    Interval.surplus p U m < target p U M 2 (l.length + r.length) ∧
    guards (states l ++ states r) p U (room n U M)

def protectedString (n : Nat) (z : List Row) :=
  ∃ p a U M, within a (states z) ∧ Prices p a U M ∧
    Interval.surplus p U z < target p U M 2 0 ∧ guards a p U (room n U M)

private theorem target_add (p : K → Nat) (U M : Int) (k R : Nat) :
    target p U M k R = target p U M k 0 + U*(R:Int) := by
  simp only [target,Int.mul_sub,Int.natCast_zero,Int.mul_zero]; omega

theorem armsProtected (pass : protectedArms n b a e) : protectedString n (b++a++e) := by
  obtain ⟨p,U,M,ok,h,g⟩ := pass
  have sub : within (states a) (states (b++a++e)) := by
    simp only [within,hits,states,List.flatMap_append,List.map_append,List.mem_append]
    exact fun _ hi => .inl (.inr hi)
  refine ⟨p,_,U,M,sub,ok,?_,g⟩
  rw [surplusAdd,surplusAdd,show Interval.surplus p U a = - (U*(a.length:Int)) by
    rw [Interval.surplus,Payment.zeroValue p _ ok.test.1,Int.zero_sub]]
  rw [target_add] at h
  omega

theorem bridgeProtected (pass : protectedBridge n l m r) : protectedString n (l++m++r) := by
  obtain ⟨p,U,M,ok,h,g⟩ := pass
  have sub : within (states l ++ states r) (states (l++m++r)) := by
    simp only [within,hits,states,List.flatMap_append,List.map_append,List.mem_append]
    exact fun _ hi => hi.imp_left Or.inl
  refine ⟨p,_,U,M,sub,ok,?_,g⟩
  rw [surplusAdd,surplusAdd]
  have fixed := Payment.zeroValue p _ ok.test.1
  rw [Payment.valueAppend] at fixed
  rw [target_add,Int.natCast_add,Int.mul_add] at h
  unfold Interval.surplus at h ⊢
  omega

private theorem wholePay (n : Nat) (s : Int) (hn : 1 ≤ n)
    (sub : within a u) (ok : Prices p a U M)
    (h : Payment.value p u - U*openCost u < target p U M 2 0)
    (guard : guards a p U (room n U M)) : protects [u] n s := by
  refine ⟨a,p,U,M,0,room n U M,by simpa using sub,ok.test,ok.scale,ok.limit,by omega,?_,guard⟩
  have hh : Payment.value p u - U*openCost u < Payment.full p - U*136 + (U-M) := by
    simpa [target,Int.mul_neg,Int.sub_eq_add_neg] using h
  have c := ok.limit
  have e : room n U M + (U-M) ≤ 1 + ((n:Int)-1)*(U-M) := by
    by_cases one : n = 1
    · simp [room,one];omega
    · have := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ (n:Int)-1 by omega)
        (show 0 ≤ U-M by omega)
      simp [room,one];omega
  rw [Int.mul_sub,Int.mul_comm ((n:Int)-1) U,Int.mul_sub] at e
  simp only [lhs,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.length_singleton,Int.natCast_one,
    Int.mul_sub,Int.mul_add,Int.mul_zero,Int.sub_zero]
  omega

theorem orientedPay (v : Dense.Valid w) (repr : states w = u) (cost : openCost u = w.length)
    (dir : z=w ∨ z=Dense.back w) (hn : 1 ≤ n) (pass : protectedString n z) : protects [u] n s := by
  obtain ⟨p,a,U,M,sub,ok,h,g⟩ := pass
  rcases dir with e|e
  · rw [e,repr] at sub
    exact wholePay n s hn sub ok (by simpa [e,Interval.surplus,repr,cost] using h) g
  · rw [e,Dense.states_back v.sizes,repr] at sub
    change within a (flip u) at sub
    have backSub : within (flip a) u := by
      intro i hi
      have t := sub _ ((hit_flip _ _).mp hi)
      simpa [hit_flip] using t
    have backTest : Prices (MovePrice.reflected p) (flip a) U M := by
      refine ⟨ok.scale,ok.limit,MovePrice.transport_flip ?_⟩
      exact ok.test.replace (by simp [hit_flip])
    have backGuard : guards (flip a) (MovePrice.reflected p) U (room n U M) := by
      exact (g.replace (b:=flip (flip a)) (by simp [hit_flip])).reflect
    apply wholePay n s hn backSub backTest _ backGuard
    rw [target,MovePrice.full_flip,MovePrice.value_flip,cost]
    rw [e,Interval.surplus,Dense.states_back v.sizes,repr,Dense.back_length] at h
    exact h

def sparseArms := ∀ n z l f b t, Case 2 z l f b t → z.length ≤ 108 →
  23 ≤ Ends.D z → (n=1 → 28 ≤ Ends.D z) → Ends.Long t →
  ∃ a e, t = a++e ∧ protectedArms n b a e

def sparseBridges := ∀ n z l f b t m, Case 2 z l f b t → z.length ≤ 108 →
  23 ≤ Ends.D z → (n=1 → 28 ≤ Ends.D z) → t.length ≤ 20 → Ends.Bridge z l f b t m →
  protectedBridge n l m t

theorem longPay (arms : sparseArms) (bridge : sparseBridges)
    (good : Cuts.good u) (lo : 29 ≤ openCost u) (hi : openCost u ≤ 108)
    (sc : 2 ≤ score u) (more : n=1 → 7 ≤ score u) (hn : 1 ≤ n) : protects [u] n s := by
  obtain ⟨w,z,l,f,b,t,v,repr,cost,drift,d⟩ :=
    Ends.goodEnds u good (by omega) (by omega)
  have sz := d.sameLength
  have same := d.sameDrift
  have c : Case 2 z l f b t :=
    ⟨d.valid,d.cuts,d.longer,by omega,by omega,.inr ⟨rfl,by omega⟩⟩
  apply orientedPay v repr cost d.direction hn
  rcases d.cases with long|⟨short,m,j⟩
  · obtain ⟨a,e,split,pass⟩ := arms n _ _ _ _ _ c (by omega) (by omega)
      (by intro e;have := more e;omega) long
    rw [c.cuts.right,split,←List.append_assoc]
    exact armsProtected pass
  · rw [(j.parts c.cuts c.valid).1]
    exact bridgeProtected (bridge n _ _ _ _ _ _ c (by omega) (by omega)
      (by intro e;have := more e;omega) short j)
end Seven.PositiveBridge

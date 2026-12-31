import SevenPlus.NormalIntervals
namespace Seven.Cuts.Early.Interval
open Prefix Whole ClassTree

private theorem target_add (p : K → Nat) (U M : Int) (k R : Nat) :
    target p U M k R = target p U M k 0 + U*(R:Int) := by
  simp only [target,Int.mul_sub,Int.natCast_zero,Int.mul_zero]; omega

theorem noArms (need : Required k (b++a++e)) : ¬ armsPass k b a e := by
  rintro ⟨p,U,M,ok,strict⟩
  have sub : within (states a) (states (b++a++e)) := by
    simp only [within,hits,states,List.flatMap_append,List.map_append,List.mem_append]
    exact fun _ hi => .inl (.inr hi)
  have wanted := need _ _ _ _ sub ok
  rw [surplusAdd,surplusAdd] at wanted
  have fixed : surplus p U a = - (U*(a.length:Int)) := by
    rw [surplus,Payment.zeroValue p _ ok.test.1,Int.zero_sub]
  rw [fixed] at wanted
  rw [target_add] at strict
  omega

theorem noBridge (need : Required k (l++m++r)) : ¬ bridgePass k l m r := by
  rintro ⟨p,U,M,ok,strict⟩
  have sub : within (states l ++ states r) (states (l++m++r)) := by
    simp only [within,hits,states,List.flatMap_append,List.map_append,List.mem_append]
    exact fun _ hi => hi.imp_left Or.inl
  have wanted := need _ _ _ _ sub ok
  rw [surplusAdd,surplusAdd] at wanted
  have fixed := Payment.zeroValue p _ ok.test.1
  rw [Payment.valueAppend] at fixed
  rw [target_add,Int.natCast_add,Int.mul_add] at strict
  unfold surplus at wanted strict
  omega

theorem rejectCase (arms : LongTests) (bridges : BridgeTests) (c : Case k z l f b t)
    (cases : Ends.Long t ∨ (t.length ≤ 20 ∧ ∃ m, Ends.Bridge z l f b t m))
    (need : Required k z) : False := by
  rcases cases with long|⟨short,m,j⟩
  · obtain ⟨a,e,split,pass⟩ := arms _ _ _ _ _ _ c long
    rw [c.cuts.right,split,←List.append_assoc] at need
    exact noArms need pass
  · rw [(j.parts c.cuts c.valid).1] at need
    exact noBridge need (bridges _ _ _ _ _ _ _ c short j)

theorem rejectLong (arms : LongTests) (bridges : BridgeTests) (q : Config)
    (h : Ledger q.p q.ws ks ss ps ac) (low : discounted q.p q.ws ≤ 136) :
    ∀ u, ¬ longTest (ks++ss) u := by
  rintro u ⟨mem,lo,hi,pos,only⟩
  obtain ⟨w,z,l,f,b,t,v,repr,cost,drift,d⟩ :=
    Ends.goodEnds u (h.allGood u mem) (by omega) (by omega)
  have sz := d.sameLength
  have same := d.sameDrift
  have mass : (states z).length = u.length := by
    unfold Ends.D at same
    rw [repr] at same
    omega
  have nonempty := List.length_pos_of_mem mem
  by_cases one : (ks++ss).length = 1
  · obtain ⟨g,s⟩ := only one
    unfold earning charge at g
    have c : Case 1 z l f b t :=
      ⟨d.valid,d.cuts,d.longer,by omega,by omega,.inl ⟨rfl,by omega,by omega⟩⟩
    exact rejectCase arms bridges c d.cases
      (required q h low mem (by omega) v repr cost d.direction)
  · have c : Case 2 z l f b t :=
      ⟨d.valid,d.cuts,d.longer,by omega,by omega,.inr ⟨rfl,by omega⟩⟩
    exact rejectCase arms bridges c d.cases
      (required q h low mem (by omega) v repr cost d.direction)

end Seven.Cuts.Early.Interval

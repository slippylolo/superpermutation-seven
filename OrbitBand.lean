import OrbitBasis

namespace Seven.PositiveBridge.High.Orbit

def pair (xs : Path) := (xs.length,holes xs)
def key (ex : Bool) (xs : Path) := bucket ex (pair xs)
theorem Gravity.member (s : Gravity xs) : pair xs∈shapes := by
  have k:=s.shape
  simp only [Orbit.shape,decide_eq_true_eq] at k
  apply List.mem_flatMap.mpr
  exact ⟨xs.length,List.mem_range.mpr (by omega),List.mem_map.mpr
    ⟨holes xs,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),s.shape⟩,rfl⟩⟩

theorem Gravity.limits (s : Gravity xs) (e : xs=p++u++t) :
    u.length ≤ size u ∧ size u ≤ 6*u.length := by
  refine ⟨?_,by have := s.cheap _ _ _ e;omega⟩
  induction u generalizing p with
  | nil => simp [size]
  | cons z u ih =>
    have w:=journey_width s.survived.journey (show z∈xs by simp [e])
    obtain ⟨i,_,eq⟩:=List.mem_map.mp w
    have len : z.2=i+1:=congrArg Prod.snd eq.symm
    have next:=ih (p:=p++[z]) (by simp [e])
    change u.length+1 ≤ z.2+size u
    omega

theorem Gravity.breakdown (s : Gravity xs) (e : xs=p++u++t) :
    holes xs=holes p+holes u+holes t := by
  have a:=s.limits (p:=[]) (u:=p) (t:=u++t) (by simp [e])
  have b:=s.limits e
  have c:=s.limits (p:=p++u) (u:=t) (t:=[]) (by simp [e])
  simp only [e,holes,List.length_append,addSize]
  omega

theorem Gravity.sizeH (s : Gravity xs) (e : xs=p++u++t) :
    size u+holes u=6*u.length := by
  have a:=s.limits e
  unfold holes
  omega

theorem Gravity.angle (s : Gravity xs) (e : xs=p++t) :
    holes p*xs.length ≤ p.length*holes xs ∧ t.length*holes xs ≤ holes t*xs.length := by
  have mean:=(Bool.and_eq_true_iff.mp s.survived.possible).2
  have q := of_decide_eq_true (List.all_eq_true.mp mean p.length
    (List.mem_range.mpr (by simp [e];omega)))
  have w : p.length * size xs ≤ xs.length * size p := by simpa [e] using q
  have a:=s.sizeH (p:=[]) (u:=p) (t:=t) (by simp [e])
  have b:=s.sizeH (p:=p) (u:=t) (t:=[]) (by simp [e])
  have c:=s.sizeH (p:=[]) (u:=xs) (t:=[]) (by simp)
  have v:=congrArg (xs.length * ·) a
  have z:=congrArg (p.length * ·) c
  have d:=s.breakdown (u:=[]) (by simpa using e : xs=p++[]++t)
  have xd:=congrArg (xs.length * ·) d
  have xk:=congrArg (· * holes xs) (show xs.length=p.length+t.length by simp [e])
  simp only [show holes []=0 from rfl,Nat.add_zero,Nat.mul_add,Nat.add_mul] at xd xk v z
  rw [Nat.mul_comm xs.length (holes p)] at xd v
  rw [Nat.mul_comm xs.length (holes t)] at xd
  have comm : xs.length*(6*p.length)=p.length*(6*xs.length) := by ac_rfl
  omega

theorem screen (s : Gravity xs) (e : xs=p++u++t) (ex : Bool) :
    (lookup (build ex).allows (p.length+t.length) (holes p+holes t)).testBit (key ex xs) ∧
    (lookup (build ex).front p.length (holes p)).testBit (key ex xs) ∧
    (lookup (build ex).rear t.length (holes t)).testBit (key ex xs) := by
  have n : xs.length=p.length+u.length+t.length:= by simp only [e,List.length_append]
  have h:=s.breakdown e
  have ok:=s.shape
  simp only [Orbit.shape,decide_eq_true_eq] at ok
  have mid:=s.cheap _ _ _ e
  have bound:=s.limits e
  have z:=s.sizeH e
  have f:=(s.angle (p:=p) (t:=u++t) (by simp [e])).1
  have b:=(s.angle e).2
  simp only [build,key]
  rw [field_eq (by omega) (by omega),field_eq (by omega) (by omega),field_eq (by omega) (by omega)]
  refine ⟨mask_bit s.member ?_,mask_bit s.member ?_,mask_bit s.member ?_⟩
  · apply decide_eq_true
    simp only [tag,pair]
    rw [show xs.length-(p.length+t.length)=u.length by omega]
    omega
  · exact decide_eq_true f
  · exact decide_eq_true b

theorem last (s : Gravity xs) (ex : Bool) :
    (lookup (build ex).finish xs.length (holes xs)).testBit (key ex xs) := by
  have ok:=s.shape
  simp only [Orbit.shape,decide_eq_true_eq] at ok
  simp only [build,key]
  rw [field_eq (by omega) (by omega)]
  exact mask_bit s.member (by simp [done,tag,pair])

end Seven.PositiveBridge.High.Orbit

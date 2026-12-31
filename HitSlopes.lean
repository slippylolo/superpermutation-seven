import TwoHitProof
namespace Seven.PositiveBridge.High.Hits

theorem point (s : Survives stems xs) (e : xs=a++b) :
    a.length * size xs ≤ xs.length * size a := by
  have h := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp s.possible).2 a.length
      (List.mem_range.mpr (by simp [e];omega)))
  simpa [e] using h

theorem rise (s : Survives stems xs) (e : xs=a++b) :
    5251*a.length ≤ 1000*size a := by
  obtain ⟨lo,_,rich,_,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp s.possible).1
  have lim := s.limit
  have rate := Nat.mul_le_mul_left a.length (show 5251*xs.length ≤ 1000*size xs by omega)
  have first := point s e
  apply Nat.le_of_mul_le_mul_left (c:=xs.length) _ (by omega)
  grind

theorem sink (s : Survives stems xs) (cap : 3*size xs ≤ 16*xs.length) (e : xs=a++b) :
    3*size b ≤ 16*b.length := by
  have first := point s e
  have last : xs.length*size b ≤ b.length*size xs := by
    simp only [e,List.length_append,addSize,Nat.add_mul,Nat.mul_add] at first ⊢
    omega
  have lo := (of_decide_eq_true (Bool.and_eq_true_iff.mp s.possible).1).1
  have rate := Nat.mul_le_mul_left b.length cap
  apply Nat.le_of_mul_le_mul_left (c:=xs.length) _ (by omega)
  grind

theorem frontSlope (s : Survives stems xs) (e : xs=p++u) :
    slope (forward t) p.length (size p) u := by
  intro a b h
  have step := rise s (a:=p++a) (b:=b) (by simp [e,h])
  simpa [correct,forward,addSize,Nat.mul_comm] using step

theorem revSize (a : Path) : size a.reverse=size a := by simp [size]
theorem revCharge (a : Path) : charge f a.reverse=charge f a := by simp [charge]

theorem backSlope (s : Survives stems xs) (cap : 3*size xs ≤ 16*xs.length) (e : xs=p++v++u) :
    slope (backward j p t) 0 0 u.reverse := by
  intro a b h
  have rev : u=b.reverse++a.reverse := by simpa using congrArg List.reverse h
  have endEq : xs=(p++v++b.reverse)++a.reverse := by simp [e,rev]
  unfold backward correct
  by_cases z : j=0
  · simpa [z,revSize,Nat.mul_comm] using sink s cap endEq
  have split : xs=p.take j++(p.drop j++v++b.reverse)++a.reverse := by
    rw [endEq]
    simp only [←List.append_assoc,List.take_append_drop]
  have hit := angleBound s.possible split
  have small := (of_decide_eq_true hit).2.2
  simpa [z,revSize,Nat.mul_comm] using small

end Seven.PositiveBridge.High.Hits

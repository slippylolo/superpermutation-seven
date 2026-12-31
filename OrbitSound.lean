import OrbitShift
namespace Seven.PositiveBridge.High.Orbit

theorem close (s : Current ex w xs p t [] a b seen band) : finish w a b band = false := by
  obtain ⟨pay,done⟩:=s.terms.allPay a.more.reverse b.more (by simpa using s.split)
  rw [amount_rev,←s.front.total,←s.rear.total] at pay
  have lastEdge : (neighbors false a.tip.1 a.tip.2).contains b.tip := by
    rw [adjacent]
    exact List.contains_iff_mem.mpr s.arc
  have n : a.n+b.n=xs.length:=by rw [s.front.count,s.rear.count,s.split];simp;omega
  have h : a.h+b.h=holes xs:=by
    rw [s.front.depth,s.rear.depth,s.gravity.breakdown s.split,show holes []=0 from rfl,Nat.add_zero]
  have mask : band &&& lookup w.grid.finish (a.n+b.n) (a.h+b.h) ≠0 := by
    apply notZero (i:=key ex xs)
    rw [n,h,s.grid,Nat.testBit_and,s.bit,last s.gravity]
    rfl
  simp [finish,List.contains_iff_mem.mp lastEdge,done,mask,show ¬a.value+b.value<w.fullPay by omega]

theorem impossible (s : Current ex w xs p t u a b seen band)
    (yes : walk w fuel a b seen band) : False := by
  induction fuel generalizing a b seen band u with
  | zero => cases yes
  | succ fuel ih =>
    rw [walk] at yes
    obtain ⟨finish,next⟩:=Bool.and_eq_true_iff.mp yes
    cases u with
    | nil => rw [close s] at finish;cases finish
    | cons z u =>
      obtain ⟨r,m,h⟩:=currentFront s
      have f : (moves w false a b seen band).isEmpty = false := by
        cases eq:moves w false a b seen band with
        | nil=>simp [eq] at m
        | cons=>rfl
      obtain bad|⟨l,x,e⟩:=List.eq_nil_or_concat (z::u)
      · cases bad
      rw [List.concat_eq_append] at e
      rw [e] at s
      obtain ⟨q,k,g⟩:=currentRear s
      have b : (moves w true b a seen band).isEmpty = false := by
        cases eq:moves w true b a seen band with
        | nil=>simp [eq] at k
        | cons=>rfl
      simp only [f,b,Bool.false_eq_true,↓reduceIte] at next
      split at next
      · exact ih g (List.all_eq_true.mp next _ k)
      · exact ih h (List.all_eq_true.mp next _ m)

theorem reject (s : Gravity xs) (e : xs=p++u++t) (nz : p≠[]) (g : w.grid=build ex)
    (pay : Terms w xs p t) (ok : start w p t) : False := by
  have low:=pay.partialPay [] u [] (by simp [e])
  have bit:=limits_ok (ex:=ex) s e
  rw [←g] at bit
  simp only [start,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  rcases ok with (h|h)|h
  · exact notZero bit h
  · change w.minPay≤0 at low;omega
  apply impossible (ex:=ex) (xs:=xs) (p:=p) (t:=t) (u:=u) _ h
  refine ⟨s,g,pay,by simp [left,right,e],?_,?_,?_,clear s e,bit⟩
  · simpa only [left,right,endpoints] using segmentArc s.survived e nz
  · simp only [left,List.reverse_nil,List.append_nil]
    exact ⟨rfl,rfl,rfl,[],[],rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,[],[],rfl,rfl⟩

end Seven.PositiveBridge.High.Orbit

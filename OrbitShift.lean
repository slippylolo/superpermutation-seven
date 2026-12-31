import OrbitRules
namespace Seven.PositiveBridge.High.Orbit
open Fast

structure Current (ex : Bool) (w : Walk) (xs p t u : Path) (a b : Side) (seen band : Nat) : Prop where
  gravity : Gravity xs
  grid : w.grid=build ex
  terms : Terms w xs p t
  split : xs=(p++a.more.reverse)++u++(b.more++t)
  arc : passage a.tip u b.tip
  front : Known w a (p++a.more.reverse)
  rear : Known w b (b.more++t)
  free : clearOf seen u
  bit : band.testBit (key ex xs)

theorem join_holes (a : size p≤6*p.length) (b : size t≤6*t.length) :
    holes (p++t)=holes p+holes t := by
  simp only [holes,addSize,List.length_append]
  omega

theorem once {w : Walk} (pick : r ∈ neighbors back a.tip.1 a.tip.2)
    (nz : (window w.grid back (a.n+1) (a.h+(6-r.2)) b.n b.h band).testBit i)
    (hi : w.minPay≤a.value+w.get r+b.low) (free : seen &&& claim r=0) :
    ∃ j∈moves w back a b seen band, j.row=r ∧ j.h=a.h+(6-r.2) ∧
      j.value=a.value+w.get r ∧ j.band.testBit i := by
  have h:=notZero nz
  let k:=window w.grid back (a.n+1) (a.h+(6-r.2)) b.n b.h band
  refine ⟨⟨r,_,_,k⟩,List.mem_filterMap.mpr ⟨r,pick,?_⟩,rfl,rfl,rfl,nz⟩
  simp [choose,h,shadow_ok,free,show ¬ a.value+w.get r+b.low<w.minPay by omega,k]

theorem currentFront (s : Current ex w xs p t (z::u) a b seen band) :
    ∃ j∈moves w false a b seen band, Current ex w xs p t u (step a j) b (seen|||shadow j.row) j.band := by
  let l:=p++a.more.reverse
  let r:=b.more++t
  have sp : xs=(l++[z])++u++r:=by simp [s.split,l,r]
  have cl:=s.front.count
  have cr:=s.rear.count
  have hl:=s.front.depth
  have hr:=s.rear.depth
  have one := (s.gravity.limits (p:=l) (u:=[z]) (t:=u++r) (by simp [sp])).2
  have pre := (s.gravity.limits (p:=[]) (u:=l) (t:=z::u++r) (by simp [sp])).2
  have hh : holes (l++[z])=a.h+(6-z.2) := by
    rw [join_holes pre one,hl];simp [holes,size,l]
  have win:=(window_ok s.gravity sp s.bit).1
  rw [←s.grid,hh] at win
  have len : (l++[z]).length=a.n+1:=by simp [cl,l,Nat.add_assoc]
  rw [len,show r.length=b.n from cr.symm,show holes r=b.h from hr.symm] at win
  obtain ⟨f,g,e,k⟩:=s.rear.bottom
  have h:=s.terms.partialPay (a.more.reverse++[z]) (u++f) g (by simp [sp,l,r,e])
  have high : w.minPay≤a.value+w.get z+b.low:=by
    rw [amount_join,amount_rev,show amount w [z]=w.get z by simp [amount],←s.front.total,←k] at h
    exact h
  have take : z∈neighbors false a.tip.1 a.tip.2:=by rw [adjacent];exact s.arc.1
  obtain ⟨j,m,row,dep,pay,bit⟩:=once take win high (s.free _ (.head _))
  have init:=knownStep s.front (q:=l++[z]) (by rw [dep,hh]) (by simp [l,Nat.add_assoc]) (by rw [pay,row])
  have eq : p++(step a j).more.reverse=l++[z] := by simp [step,l,row]
  refine ⟨j,m,s.gravity,s.grid,s.terms,by rw [eq];exact sp,?_,by rw [eq];exact init,s.rear,?_,bit⟩
  · change passage j.row u b.tip
    rw [row];exact s.arc.2
  · intro x hit
    have pr:=s.gravity.survived.apart
    rw [s.split,List.pairwise_append,List.pairwise_append] at pr
    have h:= (List.pairwise_cons.mp pr.1.2.1).1 x hit
    rw [Nat.and_or_distrib_right,s.free _ (.tail _ hit),shadow_ok,row,h];rfl

theorem currentRear (s : Current ex w xs p t (u++[z]) a b seen band) :
    ∃ j∈moves w true b a seen band, Current ex w xs p t u a (step b j) (seen|||shadow j.row) j.band := by
  let l:=p++a.more.reverse
  let r:=b.more++t
  have sp : xs=l++u++([z]++r):=by simp [s.split,l,r]
  have cl:=s.front.count
  have cr:=s.rear.count
  have hl:=s.front.depth
  have hr:=s.rear.depth
  have one := (s.gravity.limits (p:=l++u) (u:=[z]) (t:=r) (by simp [sp])).2
  have pre := (s.gravity.limits (p:=l++u++[z]) (u:=r) (t:=[]) (by simp [sp])).2
  have hh : holes ([z]++r)=b.h+(6-z.2) := by
    rw [join_holes one pre,hr];simp [holes,size,r,Nat.add_comm]
  have win:=(window_ok s.gravity sp s.bit).2
  rw [←s.grid,hh] at win
  have len : ([z]++r).length=b.n+1:=by simp [cr,r]
  rw [len,show l.length=a.n from cl.symm,show holes l=a.h from hl.symm] at win
  obtain ⟨f,g,e,k⟩:=s.front.bottom
  have h:=s.terms.partialPay g.reverse (f.reverse++u) ([z]++b.more) (by simp [sp,l,r,e])
  have high : w.minPay≤b.value+w.get z+a.low:=by
    rw [amount_join,amount_rev,show amount w [z]=w.get z by simp [amount],←s.rear.total,←k] at h
    omega
  have m : z∈xs:=by simp [sp]
  obtain ⟨arc,con⟩ := passage_last s.arc
  have take : z∈neighbors true b.tip.1 b.tip.2:=by
    rw [adjacent]
    change z∈prevRows b.tip
    exact previous (journey_width s.gravity.survived.journey m) (s.gravity.survived.ids _ m) con
  obtain ⟨j,jm,row,dep,pay,bit⟩:=once take win high (s.free z (by simp))
  have init:=knownStep s.rear (q:=[z]++r) (by rw [dep,hh]) (by simp [r]) (by rw [pay,row])
  have eq : (step b j).more++t=[z]++r := by simp [step,r,row]
  refine ⟨j,jm,s.gravity,s.grid,s.terms,by rw [eq];exact sp,?_,s.front,by rw [eq];exact init,?_,bit⟩
  · change passage a.tip u j.row
    rw [row];exact arc
  · intro x hit
    have pr:=s.gravity.survived.apart
    rw [s.split,List.pairwise_append,List.pairwise_append] at pr
    have h:= (List.pairwise_append.mp pr.1.2.1).2.2 x hit z (by simp)
    rw [Nat.and_or_distrib_right,s.free _ (List.mem_append_left _ hit),shadow_ok,row,Nat.and_comm (claim z),h];rfl
end Seven.PositiveBridge.High.Orbit

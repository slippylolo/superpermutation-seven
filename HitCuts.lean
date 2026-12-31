import HitSlopes
namespace Seven.PositiveBridge.High.Hits
open Fast

theorem arms (s : Survives stems xs) (large : 32 ≤ xs.length) (cap : 3*size xs ≤ 16*xs.length)
    (t : Fast.Table) (e : xs=p++u) (nz : p≠[]) (budget : p.length+f+b ≤ 32)
    (front : test (forward t) f (endpoint seed p) (reservations p) p.length (size p) (-x))
    (rear : test (backward j p t) b seed (reservations p) 0 0 (-y)) :
    ∃ a mid r, u=a++mid++r ∧ charge t a≤x ∧ charge t r≤y := by
  have pr := s.apart
  rw [e,List.pairwise_append] at pr
  have no := clearReservations pr.2.2
  have ar := segmentArc s (p:=p) (u:=u) (t:=[]) (by simpa using e) nz
  have len : f+b ≤ u.length := by rw [e,List.length_append] at large;omega
  obtain ⟨a,v,split,lim,hit⟩ := finds _ front (frontTrack _ ar) no pr.2.1 (by omega) (frontSlope s e)
  change -x+charge t a ≤ 0 at hit
  have joint : xs=p++a++v := by simp [e,split]
  have bk := segmentArc s (p:=p++a) (u:=v) (t:=[]) (by simpa using joint) (by simp [nz])
  have ok : ∀ r∈v.reverse, r.1<5040 ∧ r∈widths r.1 := by
    intro r h
    have m : r∈xs := by simp [joint,List.mem_reverse.mp h]
    exact ⟨s.ids _ m,journey_width s.journey m⟩
  have arc := backTrack (backward j p t) (backDir ..) seed (xs:=v.reverse)
    (a:=endpoint seed (p++a)) (by simpa using bk) ok
  have free : clearOf (reservations p) v.reverse := by
    intro r h;exact no _ (by simp [split,List.mem_reverse.mp h])
  have tail : v.reverse.Pairwise (fun a b=>claim a &&& claim b=0) := by
    rw [split,List.pairwise_append] at pr
    rw [List.pairwise_reverse]
    exact List.Pairwise.imp (fun h=>by rw [Nat.and_comm];exact h) pr.2.1.2.1
  have cnt : b≤v.reverse.length := by rw [split,List.length_append] at len;simp;omega
  obtain ⟨r,mid,h,_,q⟩ := finds _ rear arc free tail cnt (backSlope s cap joint)
  rw [backTable] at q
  have rev : v=mid.reverse++r.reverse := by simpa using congrArg List.reverse h
  exact ⟨a,mid.reverse,r.reverse,by simp [split,rev],by omega,by rw [revCharge];omega⟩
end Seven.PositiveBridge.High.Hits

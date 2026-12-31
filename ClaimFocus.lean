import CycleRules
import SevenPlus.Payment

namespace Seven.PositiveBridge
open ClassTree Prefix

def touches (p : List V) (r : Row) := ∃ a, hits cls p a ∧ hits cls (claims r) a

theorem separated.transfer (h : separated parts u a) (m : p ∈ parts)
    (ha : hits cls p a) (hb : hits cls p b) : separated parts u b := by
  obtain ⟨D,inc,no,uncross⟩ := h
  exact ⟨D,inc,fun db => uncross p m ⟨b,a,hb,ha,db,no⟩,uncross⟩

theorem Chosen.touchApart (c : Chosen q j rest) (h : Closed j (r::(us++t::vs)))
    (memb : p ∈ q.p::rest) : ¬ (touches p r ∧ touches p t) := by
  obtain ⟨y,m,eq,one⟩ := h.place (by simp)
  have h' : Closed j (t::(vs++r::us)) := Closed.flip (a:=r::us) (b:=t::vs) h
  obtain ⟨z,n,en,two⟩ := h'.place (by simp)
  have rHit := fun a ha => hitStates (vs++r::us) r (by simp) a ha
  have tHit := fun a ha => hitStates (us++t::vs) t (by simp) a ha
  rw [eq] at tHit
  rw [en] at rHit
  have all (a : K) (ha : hits cls j a) : hits cls (y::m) a ∨ hits cls (z::n) a := by
    rcases (one.cover a).mp ha with hit|hit
    · exact .inr (rHit _ hit)
    · exact .inl hit
  rintro ⟨⟨a,pa,A⟩,⟨b,pb,B⟩⟩
  rcases claimCases _ _ A with ha|⟨f,e⟩ <;> rcases claimCases _ _ B with hb|⟨g,k⟩
  · have perm : (q.p::q.ws).Perm (j::q.p::rest) :=
      (c.perm.cons _).trans (List.Perm.swap ..)
    have only := (Payment.rerootBound (fun _ => 0) _ _ q.tree _ _ perm).2 p memb
    have same := only a b ((one.cover a).mpr (.inl ha)) pa ((two.cover b).mpr (.inl hb)) pb
    exact c.disjoint h _ A (same.symm ▸ B)
  · obtain ⟨_,inc,no,_⟩ := (c.five two g).transfer memb (k ▸ pb) pa
    exact no (inc _ (rHit _ ha))
  · obtain ⟨_,inc,no,_⟩ := (c.five one f).transfer memb (e ▸ pa) pb
    exact no (inc _ (tHit _ hb))
  · have common := (c.five one f).transfer memb (e ▸ pa) (k ▸ pb)
    exact disjointCuts q c.perm all common (c.five two g) rfl

private theorem Chosen.focusSegment (c : Chosen q j rest) (a b : List Row)
    (h : Closed j (a++b)) (m : p ∈ q.p::rest) :
    a.Pairwise (fun r t => ¬ (touches p r ∧ touches p t)) := by
  induction a generalizing b with
  | nil => simp
  | cons r rs ih =>
    have rot : Closed j (rs++(b++[r])) := by
      simpa [List.append_assoc] using Closed.flip (a:=[r]) (b:=rs++b) h
    refine List.pairwise_cons.mpr ⟨?_,ih _ rot⟩
    intro t mem
    obtain ⟨u,v,e⟩ := List.append_of_mem mem
    apply c.touchApart (us:=u) (vs:=v++b) _ m
    simpa [e,List.append_assoc] using h

theorem Chosen.focusClaims (c : Chosen q j rest) (h : Closed j rs) (m : p ∈ q.p::rest) :
    rs.Pairwise (fun r t => ¬ (touches p r ∧ touches p t)) :=
  c.focusSegment rs [] (by simpa) m

theorem Closed.kernelClaims (cl : Closed j rs) (mn : q.minimal) (third : Reflection.tertiary q)
    (mem : j ∈ q.ws) (np : cycleCost j ≠ 1) (long : 7 ≤ j.length) :
    rs.Pairwise (fun r t => ¬ (touches q.p r ∧ touches q.p t)) := by
  obtain ⟨a,b,e⟩ := List.append_of_mem mem
  have c : Chosen q j (a++b) := ⟨mn,third,by rw [e];exact List.perm_middle,np,long⟩
  exact c.focusClaims cl (.head _)
end Seven.PositiveBridge

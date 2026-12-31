import CyclePlace
namespace Seven.PositiveBridge
open ClassTree Prefix

private theorem rotateParts (a b : List V) (h : Cuts.Rot w (a++b)) :
    Cuts.Rot w (b++a) := by
  induction a generalizing b with
  | nil => simpa using h
  | cons x xs ih =>
    have step : ∀ l : List V, Cuts.Rot w (x::l) → Cuts.Rot w (l++[x]) := by
      intro l hx
      cases l with
      | nil => exact hx
      | cons y ys => exact .step hx
    have hh := step (xs++b) h
    rw [List.append_assoc] at hh
    simpa [List.append_assoc] using ih _ hh

def Closed (j : List V) (rs : List Row) :=
  Cuts.Rot j (states rs) ∧ ∃ y, Micro.Route y rs y

theorem Closed.flip (h : Closed j (a++b)) : Closed j (b++a) := by
  obtain ⟨rot,y,cl⟩ := h
  rw [states,List.flatMap_append] at rot
  obtain ⟨x,l,r⟩ := (Micro.route_append _ _ _ _).mp cl
  refine ⟨?_,x,(Micro.route_append _ _ _ _).mpr ⟨y,r,l⟩⟩
  rw [states,List.flatMap_append]
  exact rotateParts _ _ rot

private theorem finishJoin (a b : V) (xs ys : List V) :
    finish a (xs++b::ys) = finish b ys := by
  induction xs generalizing a <;> simp_all [finish]

private theorem endsRoute (h : Micro.Route x rs y) (ne : rs ≠ []) :
    ∃ m, states rs = x::m ∧ delta (finish x m) y = 2 := by
  induction rs generalizing x with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨rfl,size,z,d,_,tail⟩ := h
    obtain ⟨m,e,f⟩ := endpoints r size.1
    by_cases emp : rs=[]
    · subst rs
      change z=y at tail
      exact ⟨m,by simpa [states] using e,by simpa [f,tail] using d⟩
    obtain ⟨u,eq,step⟩ := ih tail emp
    exact ⟨m++z::u,by simp [eq,e],by rw [finishJoin];exact step⟩

theorem Closed.place (h : Closed j (r::rs)) (ne : rs ≠ []) :
    ∃ y m, states rs = y::m ∧ Place j r y m := by
  obtain ⟨rot,x,rfl,size,y,d,_,tail⟩ := h
  obtain ⟨m,eq,e⟩ := endsRoute tail ne
  exact ⟨y,m,eq,size,by simpa [eq] using rot,e,d⟩

private theorem endAt {xs : List V} (h : y::m = xs++[z]) : finish y m = z := by
  cases xs with
  | nil => simp_all [finish]
  | cons x xs =>
    have := (List.cons.inj h).2
    rw [this];exact finish_last y z xs

theorem Chosen.neighbors (c : Chosen q j rest) (h : Closed j (r::t::ts)) :
    seam r t = 2 ∧ legal r t := by
  obtain ⟨y,m,eq,one⟩ := h.place (by simp)
  have h' : Closed j (t::(ts++[r])) := Closed.flip (a:=[r]) (b:=t::ts) h
  obtain ⟨z,n,en,two⟩ := h'.place (by simp)
  obtain ⟨v,ev,_⟩ := endpoints t two.size.1
  have fst : y=t.1 := by simp [ev] at eq;grind
  obtain ⟨a,ea⟩ := rear r one.size.1
  have lastEq : finish z n = last r := by
    apply endAt (xs:=states ts++a)
    simpa [states,ea,List.append_assoc] using en.symm
  have d : seam r t = 2 := by unfold seam;rw [←fst];exact one.exit
  refine ⟨d,.inl d,?_,?_⟩
  · intro full
    simpa [d,fst] using c.leave one full
  · intro full
    simpa [d,lastEq] using c.enter two full

theorem Chosen.disjoint (c : Chosen q j rest) (h : Closed j (r::(us++t::vs))) :
    apart r t := by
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
  intro a A B
  rcases claimCases _ _ A with ha|⟨f,e⟩ <;> rcases claimCases _ _ B with hb|⟨g,k⟩
  · have sp := (Micro.treeCycles q.tree _ (c.perm.mem_iff.mpr (.head _))).1
    have nd := (one.rotation.perm.map cls).nodup_iff.mpr sp
    rw [List.map_append] at nd
    exact (List.nodup_append.mp nd).2.2 _ ha _ (tHit _ hb) rfl
  · obtain ⟨_,inc,out,_⟩ := c.five two g
    exact out (inc _ (k ▸ rHit _ ha))
  · obtain ⟨_,inc,out,_⟩ := c.five one f
    exact out (inc _ (e ▸ tHit _ hb))
  · exact disjointCuts q c.perm all (c.five one f) (c.five two g) (e.symm.trans k)

private theorem Chosen.segment (c : Chosen q j rest) (a b : List Row)
    (h : Closed j (a++b)) : lawful a ∧ a.Pairwise apart := by
  induction a generalizing b with
  | nil => simp [lawful]
  | cons r rs ih =>
    have rot : Closed j (rs++(b++[r])) := by
      simpa [List.append_assoc] using Closed.flip (a:=[r]) (b:=rs++b) h
    obtain ⟨law,pairs⟩ := ih _ rot
    have sz : sized r := by
      obtain ⟨_,y,cl⟩ := h
      exact cl.2.1
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,pairs⟩⟩
    · cases rs with
      | nil => exact sz
      | cons t ts => exact ⟨sz,(c.neighbors h).2,law⟩
    · intro t m
      obtain ⟨u,v,e⟩ := List.append_of_mem m
      apply c.disjoint (us:=u) (vs:=v++b)
      simpa [e,List.append_assoc] using h

theorem Closed.rules (cl : Closed j rs) (mn : q.minimal) (third : Reflection.tertiary q)
    (mem : j ∈ q.ws) (np : cycleCost j ≠ 1) (long : 7 ≤ j.length) :
    lawful rs ∧ rs.Pairwise apart := by
  obtain ⟨a,b,e⟩ := List.append_of_mem mem
  have c : Chosen q j (a++b) := ⟨mn,third,by rw [e];exact List.perm_middle,np,long⟩
  exact c.segment rs [] (by simpa)

theorem Opening.rules (o : Opening j rs y) (mn : q.minimal) (third : Reflection.tertiary q)
    (mem : j ∈ q.ws) (np : cycleCost j ≠ 1) (long : 7 ≤ j.length)
    (a b : List Row) (eq : rs = a++b) :
    lawful (b++a) ∧ (b++a).Pairwise apart := by
  have h : Closed j (a++b) := by rw [←eq];exact ⟨o.turn,y,o.route⟩
  exact h.flip.rules mn third mem np long

end Seven.PositiveBridge

import SevenPlus.OrientedWord

namespace Beginnings

inductive Trace : State → List Row → State → Prop where
  | done (s) : Trace s [] s
  | more {s d r t z} : (d,r) ∈ children s → Trace (advance s d r) t z → Trace s (r::t) z

end Beginnings

namespace Seven.Reflection
open Prefix

private theorem noCollision (f : Naming) (inj : Function.Injective f) (r t : Row)
    (h : apart r t) (c : Beginnings.Word) (hc : c ∈ Beginnings.claims (token f t)) :
    c ∉ Beginnings.claims (token f r) := by
  intro hr
  rw [claims_code,List.mem_map] at hc hr
  obtain ⟨a,ha,ea⟩ := hr
  obtain ⟨b,hb,eb⟩ := hc
  exact h (cls b) (List.mem_map.mpr ⟨a,ha,key_sound f inj a b (ea.trans eb.symm)⟩)
    (List.mem_map.mpr ⟨b,hb,rfl⟩)

private theorem exactShift (f : Naming) (inj : Function.Injective f) (v u : V)
    (d : Nat) (small : d < 6) (ds : delta v u < 6)
    (prefixMatch : (((code f v).take 6).drop d).IsPrefix (code f u)) :
    d = delta v u := by
  obtain ⟨tail,eq⟩ := prefixMatch
  have first := congrArg (fun w : Beginnings.Word => w[0]?) eq
  have lt : d < v.val.length := by simpa [v.property.1]
  have ul : 0 < u.val.length := by simp [u.property.1]
  have tt : delta v u < v.val.length := by simpa [v.property.1]
  have a : f v.val[d] = f u.val[0] := by
    simpa [code,whole,List.getElem?_append,v.property.1,u.property.1,small,show 0 < 6-d by omega] using first
  have fit : Fits v.val u.val (delta v u) := search_ok _ _ _
  have h := fit 0 (by simpa using ds)
  have b : v.val[delta v u] = u.val[0] := by simpa [tt,ul] using h
  exact v.property.2.getElem_inj.mp ((inj a).trans b.symm)

private theorem track (f : Naming) (inj : Function.Injective f) (s : Beginnings.State)
    (r : Row) (ts : List Row) (start : s.last = code f (last r))
    (up : rises r s.score s.heavy ts) (valid : Beginnings.Valid s (ts.map (token f))) :
    ∃ z, Beginnings.Trace s (ts.map (token f)) z ∧
      (z.score : Int) = (s.score : Int) + score (r::ts) - (5*(r.2 : Int)-26) ∧
      z.heavy = s.heavy + heavies (r::ts) := by
  induction ts generalizing r s with
  | nil => exact ⟨s,.done s,by rw [scoreSingle]; omega,rfl⟩
  | cons t ts ih =>
    obtain ⟨d,legal,rest⟩ := valid
    obtain ⟨leg,_,_,_,pos,rising⟩ := up
    have bound := legal.1
    have seamSize := leg.1
    have dEq : d = seam r t := by
      apply exactShift f inj _ _ d (by omega) (by unfold seam at seamSize; omega)
      obtain ⟨suffix,_,eq⟩ := legal.2.1
      unfold Beginnings.keep at eq
      rw [start] at eq
      exact ⟨suffix,eq⟩
    subst d
    let next := Beginnings.advance s (seam r t) (token f t)
    have atEnd : next.last = code f (last t) := rotates f t.1 (t.2-1)
    obtain ⟨z,trace,w,q⟩ := ih next t atEnd rising rest
    refine ⟨z,.more ((Beginnings.steps _ _ _).mpr legal) trace,?_,?_⟩
    · rw [scoreStep]
      change (z.score : Int) = ((s.score+5*t.2-26*(seam r t-1) : Nat) : Int)
          + score (t::ts) - (5*(t.2 : Int)-26) at w
      omega
    · rw [heavies]
      change z.heavy = s.heavy + (seam r t-2) + heavies (t::ts) at q
      omega

theorem Profile.traceTerminal (h : Profile x rs b) :
    ∃ f : Naming, Function.Injective f ∧ (∀ a, f a < 7) ∧
    ∃ t z, (terminal rs).map (token f) = Beginnings.fixed :: t ∧
      Beginnings.Trace Beginnings.root t z ∧
      (z.score : Int) = score (terminal rs) ∧ 1+t.length+z.heavy = units (terminal rs) := by
  obtain ⟨_,ok,pair,fewer,bd⟩ := terminalSpec rs h.allowed h.distinctClaims
  have top := h.top
  have best := bestScore rs
  cases eq : terminal rs with
  | nil =>
    have : score (terminal rs) = 0 := by rw [eq]; rfl
    omega
  | cons r ts =>
    rw [eq] at ok pair fewer
    obtain ⟨full,up⟩ := strictTerminal r ts ok (bd _ _ eq) (Nat.le_trans fewer h.heaviest)
    let f := rank r.1
    obtain ⟨inj,small,initial⟩ := rank_spec r.1
    have first : token f r = Beginnings.fixed := Prod.ext initial full
    obtain ⟨sep,pw⟩ := List.pairwise_cons.mp pair
    have allowed := Prefix.bridge f inj ts r 4 0 (Beginnings.claims (token f r)) pw up
      (fun t ht c hc => noCollision _ inj r t (sep t ht) c hc)
    have rootEnd : Beginnings.root.last = code f (last r) := by
      change Beginnings.turn Beginnings.fixed.1 5 = code f (last r)
      rw [last,full,←rotates,show code f r.1 = Beginnings.fixed.1 from initial]
    have valid : Beginnings.Valid Beginnings.root (ts.map (token f)) := by
      have inv : ∀ c, c ∈ Beginnings.root.taken ↔ c ∈ Beginnings.claims Beginnings.fixed := by
        simp [Beginnings.root,Std.HashSet.mem_ofList]
      apply (Beginnings.semantic _ _ _ inv).mpr
      rw [rootEnd]
      simpa [full,first,Beginnings.root] using allowed
    obtain ⟨z,tr,w,q⟩ := track f inj Beginnings.root r ts rootEnd up valid
    refine ⟨f,inj,small,ts.map (token f),z,by simp [first],tr,?_,?_⟩
    · change (z.score : Int) = 4 + score (r::ts) - (5*(r.2 : Int)-26) at w
      omega
    · change z.heavy = 0 + heavies (r::ts) at q
      simp only [units,List.length_cons,List.length_map]; omega

theorem Profile.traceExact (h : Profile x rs b) (long : 31 ≤ units (terminal rs)) :
    ∃ f : Naming, Function.Injective f ∧ (∀ a, f a < 7) ∧
    ∃ t z, (terminal rs).map (token f) = Beginnings.fixed :: t ∧
      28 ≤ t.length ∧ Beginnings.Trace Beginnings.root t z ∧
      (z.score : Int) = score (terminal rs) ∧ 1+t.length+z.heavy = units (terminal rs) := by
  obtain ⟨f,inj,small,t,z,e,tr,sc,sz⟩ := h.traceTerminal
  have len := (terminalBeginning rs h.allowed h.distinctClaims h.heaviest h.top long).1
  have count := congrArg List.length e
  simp only [List.length_cons,List.length_map] at count
  exact ⟨f,inj,small,t,z,e,by omega,tr,sc,sz⟩

theorem Profile.trace (h : Profile x rs b) (long : 31 ≤ units (terminal rs)) :
    ∃ f : Naming, Function.Injective f ∧ (∀ a, f a < 7) ∧
    ∃ t z, (terminal rs).map (token f) = Beginnings.fixed :: t ∧
      28 ≤ t.length ∧ Beginnings.Trace Beginnings.root t z ∧
      38 ≤ z.score ∧ 31 ≤ 1+t.length+z.heavy := by
  obtain ⟨f,inj,small,t,z,e,n,tr,w,c⟩ := h.traceExact long
  have top := h.top
  have best := bestScore rs
  exact ⟨f,inj,small,t,z,e,n,tr,by omega,by omega⟩

end Seven.Reflection

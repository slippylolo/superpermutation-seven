import SevenPlus.FrontGrade

namespace Seven.Front
open EndNames EndCost Prefix Reflection

theorem trace (h : Front.Context t) (p : List Row) (s : Row) (f : List Row)
    (eq : t=(p++[s])++f) (w : within (Front.graph d).fixed (occupy d (p++[s]))) :
    ∃ xs : Path, xs.length=f.length ∧ money (Front.graph d) xs=Front.payment d (p++[s]) f ∧
      route (Front.graph d) (Front.node s) (occupy d (p++[s])) xs ∧
      Front.live (units t) (fives t) (score t) (units (p++[s])) (fives (p++[s])) (score (p++[s])) xs := by
  induction f generalizing p s with
  | nil =>
    refine ⟨[],rfl,?_,trivial,?_⟩
    · simp [money,Front.payment,states,Payment.value]
    · simp [Front.live,eq]
  | cons r rs ih =>
    have more : t=((p++[s])++[r])++rs := by simpa [List.append_assoc] using eq
    have bel : t=p++s::r::rs := by simpa [List.append_assoc] using eq
    have law := cutLaw p _ (bel ▸ h.law)
    have ap := (List.pairwise_append.mp (bel ▸ h.apart)).2.1
    have dis := (List.pairwise_cons.mp ap).1 _ (.head _)
    have sz := lawfulHead _ _ law.2.2
    have free := freeRow d (eq ▸ h.apart) (eq ▸ h.law)
    have wi := w.more (Front.cell d r).mask
    rw [←occupy_add] at wi
    obtain ⟨xs,len,pay,way,ok⟩ := ih (p++[s]) r more wi
    refine ⟨(hseam s r,Front.cell d r)::xs,by simp [len],?_,?_,?_⟩
    · rw [money,pay,Front.payStep d law.2.1 sz]
    · refine ⟨Front.canStep d law.1 sz law.2.1 dis w free,⟨num r,(pieces sz).2.2,rfl⟩,free,?_⟩
      have nodeEq : (Front.cell d r).next=Front.node r := (cellFacts d r).1
      rw [nodeEq,←occupy_add];exact way
    · obtain ⟨n,D,F⟩ := Front.advance d law.2.1 sz p
      rw [Front.live,n,D,F]
      exact ⟨heavyGate h eq,Front.reaches h more (by simp),ok⟩

theorem routeStart (d : Code) (h : Front.Context (a++f)) (ne : a≠[])
    (named : a.map (token Fin.val)=d.label) (cost : units a=d.cost)
    (pts : score a=d.ceiling+d.offset) :
    ∃ xs : Path, xs.length ≤ 137 ∧ money (Front.graph d) xs=Front.payment d a f ∧
      route (Front.graph d) (finalNode d.label) (Front.graph d).fixed xs ∧
      Front.live (units (a++f)) (fives (a++f)) (score (a++f))
        d.cost (count d.label) (d.ceiling+d.offset) xs := by
  have mask : occupy d a=(Front.graph d).fixed := by rw [←startMask,named];rfl
  have fv : count d.label=fives a := by simp [count,←named,List.filter_map,token,Function.comp_def,fives]
  have eq := List.dropLast_concat_getLast ne
  have last : finalNode d.label=Front.node (a.getLast ne) := by
    rw [←named,finalNode,List.getLast?_map,List.getLast?_eq_some_getLast ne];rfl
  obtain ⟨xs,len,pay,way,loc⟩ := Front.trace (d:=d) h a.dropLast (a.getLast ne) f
    (by rw [eq]) (by rw [eq,mask];exact fun _ y=>y)
  rw [eq] at pay way loc
  refine ⟨xs,?_,pay,by rwa [last,←mask],by rwa [fv,←cost,←pts]⟩
  have := h.total
  simp only [units,List.length_append] at this
  omega

theorem valid_ok (d : Code) (v : Front.valid d=true) (h : Front.Context (a++f)) (ne : a≠[])
    (named : a.map (token Fin.val)=d.label) (cost : units a=d.cost)
    (pts : score a=d.ceiling+d.offset) :
    Front.payment d a f ≤ -85000 + if endGain (a++f) ≤ 33 then (26000:Int) else 0 := by
  obtain ⟨gen,ok⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨xs,len,pay,way,loc⟩ := Front.routeStart d h ne named cost pts
  rw [←pay]
  by_cases low : money (Front.graph d) xs ≤ -85000
  · split <;> omega
  · have gt : -85000 < 0+money (Front.graph d) xs := by omega
    have be := Front.checked _ gen h.long h.total h.high way (fun _ y=>y) len loc len gt ok
    have eq : (score (a++f)+(units (a++f):Int) ≤ 165) ↔ endGain (a++f) ≤ 33 := by
      unfold score endGain;omega
    simpa only [Int.zero_add,target,eq] using be
end Seven.Front

import SevenPlus.EndGrade
namespace Seven.EndCost
open Prefix EndNames Reflection

theorem heavyMark (h : Heavy (l++[r]) (t::ts)) : hseam r t=true := by
  obtain ⟨u,s,v,vs,eq,eq',d⟩ := h
  have a := congrArg List.reverse eq
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at a
  rw [(List.cons.inj a).1,(List.cons.inj eq').1]
  exact beq_iff_eq.mpr d

theorem routeStep (law : lawful (s::t::ts)) (apart : (s::t::ts).Pairwise Prefix.apart)
    (w : within (graph d).fixed (occupy d (t::ts)))
    (way : route (graph d) (start (s::t::ts)) (occupy d (s::t::ts)) xs) :
    route (graph d) (start (t::ts)) (occupy d (t::ts)) ((hseam s t,cell d s)::xs) := by
  rw [show start (t::ts)=node t from rfl,route]
  refine ⟨canStep d apart law w,⟨num s,(pieces law.1).2.2,rfl⟩,justFree d apart law,?_⟩
  rw [occupy_cons,show start (s::t::ts)=node s from rfl,←(stepCell d law.1).1] at way
  exact way

theorem liveStep (law : lawful (s::t::ts)) (sforce : must=true → hseam s t=true)
    (g : good d (units (s::t::ts)) (fives (s::t::ts)) (score (s::t::ts))=true)
    (ok : live d A L false (units (s::t::ts)) (fives (s::t::ts)) (score (s::t::ts)) xs) :
    live d A L must (units (t::ts)) (fives (t::ts)) (score (t::ts)) ((hseam s t,cell d s)::xs) := by
  obtain ⟨cw,cd,cf⟩ := advance d law.2.1 law.1 ts
  rw [live,cw,cd,cf]
  exact ⟨sforce,g,ok⟩

set_option maxRecDepth 8192 in
theorem trace (h : Context d r a A L) (ps tailRows : List Row)
    (e : r++a = ps.reverse++tailRows) (non : tailRows≠[])
    (w : within (graph d).fixed (occupy d tailRows))
    (force : must=true → Heavy ps.reverse tailRows) :
    ∃ xs : Path, xs.length=ps.length ∧ money (graph d) xs = payment d ps.reverse tailRows ∧
      route (graph d) (start tailRows) (occupy d tailRows) xs ∧
      live d A L must (units tailRows) (fives tailRows) (score tailRows) xs := by
  induction ps generalizing tailRows must with
  | nil =>
    have eq : r++a=tailRows := e
    refine ⟨[],rfl,?_,trivial,eq ▸ h.total,eq ▸ h.height⟩
    simp [money,payment,backCost,charged,Reflection.bridge,ticks,states,Payment.value]
  | cons s ss ih =>
    cases tailRows with
    | nil => contradiction
    | cons t ts =>
      have eq : r++a=ss.reverse++(s::t::ts) := by simpa [List.reverse_cons,List.append_assoc] using e
      have law := cutLaw ss.reverse _ (eq ▸ h.law)
      have apart := (List.pairwise_append.mp (eq ▸ h.apart)).2.1
      have wi := w.more (cell d s).mask
      rw [←occupy_cons] at wi
      obtain ⟨xs,len,pay,way,ok⟩ := ih (must:=false) (s::t::ts) eq (by simp) wi (by simp)
      refine ⟨(hseam s t,cell d s)::xs,by simp [len],?_,?_,?_⟩
      · rw [money,pay,List.reverse_cons,payStep d law.2.1 law.1]
      · exact routeStep law apart w way
      · have sforce : must=true → hseam s t=true := by
          intro m
          apply heavyMark (l:=ss.reverse) (ts:=ts)
          simpa [List.reverse_cons] using force m
        exact liveStep law sforce (reaches h eq) ok

theorem routeStart (h : Context d r a A L) :
    ∃ xs : Path, xs.length≤137 ∧ money (graph d) xs = payment d r a ∧
      route (graph d) (first d.label) (graph d).fixed xs ∧
      live d A L d.heavy d.cost (count d.label) (d.ceiling+d.offset) xs := by
  have mask : occupy d a=(graph d).fixed := by unfold occupy;rw [h.named];rfl
  have w : within (graph d).fixed (occupy d a) := by rw [mask];exact fun _ v=>v
  obtain ⟨xs,len,pay,way,ok⟩ := trace h r.reverse a (by simp) h.anchor w (by simpa using h.heavy)
  have m : count d.label=fives a := by simp [count,←h.named,List.filter_map,token,Function.comp_def,fives]
  refine ⟨xs,?_,by simpa using pay,by simpa [start,h.named,mask] using way,?_⟩
  · have := h.total
    have := h.fives
    simp only [List.length_reverse,units,List.length_append] at *
    omega
  · simpa [m,h.cost,h.drift] using ok

theorem valid_ok (d : Code) (h : valid d=true) : Back d := by
  intro r a A L c
  obtain ⟨gen,ok⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨xs,len,pay,way,loc⟩ := routeStart c
  change payment d r a ≤ _
  rw [←pay]
  let threshold := d.x-(d.c.excess:Int)*(d.ceiling-38)
  by_cases low : money (graph d) xs ≤ threshold
  · have high := c.suffix (r++a) ⟨[],rfl⟩
    have := c.height
    have := c.nonneg
    have aa : A ≤ d.ceiling-38 := by omega
    have le := Int.mul_le_mul_of_nonneg_left aa (show 0 ≤ (d.c.excess:Int) by omega)
    unfold threshold at low;omega
  · have gt : threshold < 0+money (graph d) xs := by omega
    have be := checked _ gen c.nonneg c.small way (fun _ y=>y) len loc len gt ok
    omega

end Seven.EndCost

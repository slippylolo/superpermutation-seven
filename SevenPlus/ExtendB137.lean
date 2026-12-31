import SevenPlus.ExtendBTest
import SevenPlus.EndTrace
import SevenPlus.SummitArms

namespace Seven.ExtendBack
open Prefix Reflection EndCost

private theorem next {amount : Nat} (ok : run amount g h lim (k+1) v u n D s=true) (b : Bool) (r : Item)
    (mem : r ∈ choices g v b) (z : Step) (eq : z=step g h b r)
    (hb : -(amount:Int) < s+g.limit-EndCost.toll g b) (hz : -(amount:Int) < s+z.top)
    (c : n+z.cost ≤ lim) (e : D+z.drift ≤ 0) (free : u &&& z.mask=0) :
    run amount g h lim k z.next (u ||| z.mask) (n+z.cost) (D+z.drift) (s+z.cash)=true := by
  rw [run] at ok
  have m := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 b (by cases b <;> simp)
  rcases Bool.or_eq_true_iff.mp m with halt|go
  · have := of_decide_eq_true halt; unfold EndCost.toll at hb;omega
  have o := List.all_eq_true.mp go r mem
  simp only [←eq, Bool.or_eq_true, decide_eq_true_eq] at o
  rcases o with a|a
  · omega
  · exact a

private theorem subAdd (x y z : Int) : x-y+z=x+z-y := by omega

private theorem proj (g : Graph) (h : Nat → Int) (b : Bool) (r : Item) (z : Step)
    (e : step g h b r=z) :
    z.mask=r.mask ∧ z.drift=drift b r ∧ z.cost=weight b ∧ z.next=r.next ∧
      z.cash=r.value-EndCost.toll g b := by subst z;exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem path (d : EndNames.Code) (ps ts : List Row)
    (law : lawful (ps.reverse++ts)) (ap : (ps.reverse++ts).Pairwise apart)
    (ne : ts ≠ []) (w : within (graph d).fixed (occupy d ts)) :
    ∃ xs : Path, xs.length=ps.length ∧ money (graph d) xs = payment d ps.reverse ts ∧
      route (graph d) (start ts) (occupy d ts) xs := by
  induction ps generalizing ts with
  | nil =>
    refine ⟨[],rfl,?_,trivial⟩
    simp [money,payment,backCost,charged,Reflection.bridge,ticks,states,Payment.value]
  | cons s ss ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at law ap
      have l := cutLaw _ _ law
      have a := (List.pairwise_append.mp ap).2.1
      have wi := w.more (cell d s).mask
      rw [←occupy_cons] at wi
      obtain ⟨xs,len,pay,way⟩ := ih _ law ap (by simp) wi
      refine ⟨(hseam s t,cell d s)::xs,by simp [len],?_,routeStep l a w way⟩
      rw [money,pay,List.reverse_cons,payStep d l.2.1 l.1]

private theorem suffix (b t p q : List Row) (eq : b=p++q)
    (np : ∀ u : List Int, u.IsPrefix (charged b t).reverse → u.sum ≤ 0) :
    score (q++t) ≤ score t := by
  have e : charged b t = charged p (q++t) ++ charged q t := by
    apply List.append_cancel_right (bs := ticks t)
    rw [List.append_assoc,←ticks_append,←ticks_append,←ticks_append,eq,List.append_assoc]
  have h := np (charged q t).reverse ⟨(charged p (q++t)).reverse,by rw [e,List.reverse_append]⟩
  rw [List.sum_reverse] at h
  rw [←ticks_score, ticks_append,List.sum_append,ticks_score]
  omega

set_option maxRecDepth 8192 in
private theorem sound {amount : Nat} {H : Int} (d : EndNames.Code) (k : Nat) (gen : generic (graph d)=true)
    (ps t : List Row) (law : lawful (ps.reverse++t)) (ap : (ps.reverse++t).Pairwise apart)
    (ne : t ≠ []) (w : within (graph d).fixed (occupy d t))
    (np : ∀ p q, ps.reverse=p++q → score (q++t) ≤ H)
    (size : units (ps.reverse++t) ≤ 137) (fuel : Nat) (en : ps.length ≤ fuel) (s : Int)
    (test : run amount (graph d) (ceilings (graph d) k).read (137-(d.cost:Int)) fuel
      (start t) (occupy d t) ((units t:Int)-d.cost) (score t-H) s=true) :
    s + payment d ps.reverse t ≤
      bill amount ((units (ps.reverse++t):Int)-d.cost) (score (ps.reverse++t)-H) := by
  induction ps generalizing t fuel s with
  | nil =>
    have x : s ≤ bill amount ((units t:Int)-d.cost) (score t-H) := by
      cases fuel
      · exact of_decide_eq_true test
      · exact of_decide_eq_true (Bool.and_eq_true_iff.mp test).1
    simpa [payment,backCost,charged,Reflection.bridge,ticks,states,Payment.value] using x
  | cons r rs ih =>
    cases t with
    | nil => contradiction
    | cons y ys =>
      cases fuel with
      | zero => simp at en
      | succ fuel =>
        simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at law ap size ⊢
        have l := cutLaw _ _ law
        have a := (List.pairwise_append.mp ap).2.1
        have wi := w.more (cell d r).mask
        rw [←occupy_cons] at wi
        obtain ⟨xs,len,pay,way⟩ := path d rs _ law ap (by simp) wi
        have sm : xs.length ≤ 137 := by
          simp only [units,List.length_append,List.length_reverse] at size
          omega
        have way' := routeStep l a w way
        let b := hseam r y
        have bnd := top_bound gen sm w way' k
        generalize ez : step (graph d) (ceilings (graph d) k).read (hseam r y) (cell d r)=z at bnd
        obtain ⟨zm,zd,zc,zn,zv⟩ := proj _ _ _ _ _ ez
        have cap := first_cap gen sm w way'
        rw [money,pay] at bnd
        rw [pay] at cap
        rw [payStep d l.2.1 l.1]
        have low : -(amount:Int) ≤ bill amount ((units (rs.reverse++r::y::ys):Int)-d.cost)
            (score (rs.reverse++r::y::ys)-H) := by unfold bill; split <;> omega
        have prior : ∀ p q, rs.reverse=p++q → score (q++r::y::ys) ≤ H := by
          intro p q e
          simpa [List.append_assoc] using np p (q++[r]) (by simp [List.reverse_cons,e,List.append_assoc])
        obtain ⟨cw,cd,_⟩ := advance d l.2.1 l.1 ys
        have c : (units (y::ys):Int)-d.cost+z.cost=(units (r::y::ys):Int)-d.cost := by
          rw [zc]
          omega
        have e : score (y::ys)-H+z.drift=score (r::y::ys)-H := by
          rw [zd,←cd]
          exact subAdd _ _ _
        by_cases h : s+((cell d r).value-EndCost.toll (graph d) (hseam r y)+payment d rs.reverse (r::y::ys)) ≤ -(amount:Int)
        · omega
        have ht := prior rs.reverse [] (by simp)
        simp only [List.nil_append] at ht
        have hc := unitsPlus rs.reverse (r::y::ys)
        have hb : -(amount:Int) < s+(graph d).limit-EndCost.toll (graph d) b := by unfold b;omega
        have hz : -(amount:Int) < s+z.top := by omega
        have go := next test b (cell d r) way'.1 z ez.symm hb hz (by rw [c];omega) (by rw [e];clear cd zd; omega) (by rw [zm];exact way'.2.2.1)
        rw [zm,zn,zv] at go
        rw [c,e,←occupy_cons,(stepCell d l.1).1] at go
        have hh := ih _ law ap (by simp) wi prior size fuel (by simpa using en) _ go
        omega

private theorem leftLaw (p q : List Row) (h : lawful (p++q)) : lawful p := by
  induction p with
  | nil => trivial
  | cons r rs ih =>
    cases rs with
    | nil => cases q with
      | nil => exact h
      | cons => exact h.1
    | cons => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem check_ok (d : EndNames.Code) (k : Nat) (ok : check d k=true)
    (law : lawful (b++t)) (ap : (b++t).Pairwise apart)
    (eq : t=a++f) (ne : a≠[]) (label : a.map (token Fin.val)=d.label)
    (cost : units a=d.cost) (size : units (b++t)≤137)
    (np : ∀ u : List Int, u.IsPrefix (charged b t).reverse → u.sum≤0) :
    payment d b t ≤ if 2 ≤ ((states b).length:Int)-5*backCost b t then -(d.c.score:Int) else 0 := by
  have same : charged b t=charged b a := by rw [eq,charged,bridge_first b a f ne];rfl
  rw [same] at np
  have bc : backCost b t=backCost b a := by simp only [backCost,same]
  rw [payment,bc,←payment]
  rw [eq,←List.append_assoc] at law ap size
  have sm : units (b++a)≤137 := by have := unitsPlus (b++a) f;omega
  have count : b.reverse.length ≤ 137 := by
    simp only [units,List.length_append,List.length_reverse] at sm ⊢
    omega
  have mask : occupy d a=(graph d).fixed := by unfold occupy;rw [label];rfl
  obtain ⟨gen,test⟩ := Bool.and_eq_true_iff.mp ok
  have result := sound (H:=score a) d k gen b.reverse a
    (by simpa using leftLaw _ _ law) (by simpa using (List.pairwise_append.mp ap).1)
    ne (by rw [mask];exact fun _ h=>h)
    (fun p q e=>suffix b a p q (by simpa using e) np) (by simpa using sm) 137 count 0
    (by simpa only [cost,start,label,mask,Int.sub_self] using test)
  simp only [List.reverse_reverse,Int.zero_add,bill] at result
  have h := unitsAdd b a
  simp only [score,states,List.flatMap_append,List.length_append,backCost] at result ⊢
  split at result <;> omega
end Seven.ExtendBack

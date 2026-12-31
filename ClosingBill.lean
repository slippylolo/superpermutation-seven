import TwoEnds
import Gaps

section

namespace Seven.PositiveBridge.High
open Fast

abbrev Height := Row → Int

def weight (f : Table) (r : Row) := ((info f r).pay:Int)-f.unit

def charge (f : Table) (xs : Path) := (xs.map (weight f)).sum

def shadow (r : Row) := reserved (Sole.stored plain) r.1 r.2
theorem shadow_eq (r : Row) : shadow r=claim r := by unfold shadow;rw [Sole.stored_eq];rfl

def finishArc (b a : Row) (z : Int) := decide (z ≤ 0) || !((nextRows a).contains b)

def extendArc (f : Table) (h : Height) (b : Row) : Nat → Row → Int → Nat → Bool
  | 0,a,z,_ => finishArc b a z
  | n+1,a,z,mask =>
    finishArc b a z && (nextRows a).all fun r =>
      let c := shadow r
      let t := z+weight f r
      mask &&& c != 0 || decide (t + h r ≤ 0) || extendArc f h b n r t (mask ||| c)

def arcTest (f : Table) (h : Height) (b : Row) (mask : Nat) (initial : Row) :=
  extendArc f h b 135 initial (-h initial) mask &&
    (List.range 5040).all fun i => (widths i).all fun a =>
      mask &&& shadow a != 0 || extendArc f h b 135 a (-h a) (mask ||| shadow a)

def clearOf (mask : Nat) (xs : Path) := ∀ r∈xs, mask &&& claim r=0

theorem extendArc_sound {fuel : Nat} {a b : Row} {f : Table} {h : Height} {xs : Path}
    (all : arcTest f h b forbid initial = true)
    (hi : ∀ r∈xs, r.1<5040 ∧ r∈widths r.1)
    (apart : xs.Pairwise fun r s=>claim r &&& claim s=0)
    (unseen : clearOf forbid xs) (scan : clearOf mask xs)
    (range : xs.length≤135) (lim : xs.length≤fuel)
    (arc : passage a xs b) (run : extendArc f h b fuel a z mask=true) :
    z+charge f xs≤0 := by
  induction xs generalizing fuel a mask z with
  | nil =>
    have hit : (nextRows a).contains b = true := List.contains_iff_mem.mpr arc
    have d : finishArc b a z=true := by
      cases fuel with
      | zero => exact run
      | succ n => exact (Bool.and_eq_true_iff.mp run).1
    rw [finishArc,hit] at d
    simpa [charge] using d
  | cons r xs ih =>
    cases fuel with
    | zero => simp at lim
    | succ n =>
      have len : xs.length ≤ n := by simp at lim;omega
      have len' : xs.length ≤ 135 := by simp at range;omega
      have more := (Bool.and_eq_true_iff.mp run).2
      have one := List.all_eq_true.mp more _ arc.1
      have ev := scan r (.head _)
      have ef := unseen r (.head _)
      rw [←shadow_eq] at ev ef
      simp only [ev,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at one
      have hi' : ∀ r∈xs, r.1<5040 ∧ r∈widths r.1 := fun t m=>hi t (.tail _ m)
      have uns : clearOf forbid xs := fun t m=>unseen t (.tail _ m)
      obtain ⟨nd,tail⟩ := List.pairwise_cons.mp apart
      have avoid (k : Nat) (ok : clearOf k (r::xs)) : clearOf (k ||| shadow r) xs := by
        intro t m
        rw [Nat.and_or_distrib_right,shadow_eq,ok _ (.tail _ m),nd _ m]
        simp
      change z+(weight f r + charge f xs)≤0
      rcases one with pay|pass
      · have block := (Bool.and_eq_true_iff.mp all).2
        obtain ⟨idx,wid⟩ := hi r (.head _)
        have near := List.all_eq_true.mp block _ (List.mem_range.mpr idx)
        have test := List.all_eq_true.mp near r wid
        simp only [ef,bne_self_eq_false,Bool.false_or] at test
        have q := ih hi' tail uns (avoid _ unseen) len' len' arc.2 test
        omega
      · have q := ih hi' tail uns (avoid _ scan) len' len arc.2 pass
        omega

theorem certificate (checked : arcTest f h b mask a=true)
    (hi : ∀ r∈xs, r.1<5040 ∧ r∈widths r.1)
    (apart : xs.Pairwise fun r s=>claim r &&& claim s=0)
    (safe : clearOf mask xs) (len : xs.length≤135) (arc : passage a xs b) :
    charge f xs ≤ h a := by
  have cap := extendArc_sound checked hi apart safe safe len len arc
    (Bool.and_eq_true_iff.mp checked).1
  omega

end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High
open Fast

def reservations : Path → Nat
  | [] => 0
  | r::rs => shadow r ||| reservations rs

theorem clearReservations (d : ∀ a∈p, ∀ b∈u, claim a &&& claim b=0) :
    clearOf (reservations p) u := by
  intro b m
  induction p with
  | nil => simp [reservations]
  | cons a p ih =>
    have h := ih (fun z k=>d z (.tail _ k))
    rw [reservations,Nat.and_or_distrib_right,shadow_eq,d a (.head _) b m,h]
    simp

theorem charge_eq (f : Table) (p : Path) :
    charge f p = (payments f p:Int)-(p.length:Int)*f.unit := by
  induction p with
  | nil => simp [charge,payments]
  | cons a p ih =>
    change weight f a + charge f p = (↑((info f a).pay+payments f p):Int) - (↑(p.length+1):Int)*f.unit
    rw [ih]
    simp only [weight,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

private theorem moreMask (p : Path) (a : Lead.Mark) (v : Nat) (ok : v &&& a.mask = v) :
    v &&& (p.foldl (fun a r=>Lead.add a r (Lead.cell r)) a).mask=v := by
  induction p generalizing a with
  | nil => exact ok
  | cons r p ih =>
    rw [List.foldl_cons]
    apply ih
    change v &&& (a.mask ||| (Lead.cell r).mask)=v
    rw [Nat.and_or_distrib_left,ok]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_or]
    cases v.testBit i <;> simp

theorem extendFits (f : WholeGate.Code) (ok : fits f p) (u : Path) : fits f (p++u)=true := by
  simp only [fits,beq_iff_eq,Lead.mark,List.foldl_append] at *
  exact moreMask u _ _ ok

private theorem passage_prefix (arc : passage a (u++t) b) :
    passage a u (t.headD b) := by
  induction u generalizing a with
  | nil => cases t with
    | nil => exact arc
    | cons => exact arc.1
  | cons r rs ih => exact ⟨arc.1,ih arc.2⟩

theorem segmentArc (s : Survives stems xs) (e : xs=p++u++t) (n : p≠[]) :
    passage (endpoint seed p) u (t.headD seed) := by
  cases p with
  | nil => exact (n rfl).elim
  | cons r l =>
    have v := s.journey
    rw [e,List.append_assoc] at v
    have pass := routed (a:=r) (xs:= l++(u++t)) v
    exact passage_prefix (passage_tail (l:=l) pass)

def excludeArc (f : WholeGate.Code) (h : Height) (p t : Path) :=
  let a := endpoint seed p
  let b := t.headD seed
  let w := t++p
  !p.isEmpty && fits f w &&
  decide ((Fast.payments f.ordinary w:Int) + h a < owed f w true) &&
  approved f && arcTest (Sole.stored f.ordinary) h b (reservations w) a

theorem paidCap (s : Survives stems xs) (e : xs=p++u++t) : excludeArc f h p t=false := by
  apply Bool.eq_false_iff.mpr
  intro fail
  simp only [excludeArc,Bool.and_eq_true,decide_eq_true_eq] at fail
  obtain ⟨⟨⟨⟨ne,sub⟩,gap⟩,approv⟩,good⟩ := fail
  have n : p≠[] := by intro z; simp [z] at ne
  let w := t++p
  change (payments f.ordinary w:Int)+h (endpoint seed p)<owed f w true at gap
  have pay := (s.segments (p++u) t (w++u) [] e (by simp [w])).2 f approv
  have matched := extendFits f (p:=w) sub u
  simp only [pressure,matched,Bool.not_true,Bool.false_or,decide_eq_true_eq] at pay
  rw [Sole.stored_eq] at good
  have pr := s.apart
  rw [e,List.pairwise_append,List.pairwise_append] at pr
  have clear : clearOf (reservations w) u := by
    apply clearReservations
    intro a ha b hb
    rcases List.mem_append.mp ha with a|a
    · rw [Nat.and_comm]
      exact pr.2.2 _ (List.mem_append_right _ hb) _ a
    · exact pr.1.2.2 _ a _ hb
  have ids : ∀ r∈u, r.1<5040 ∧ r∈widths r.1 := by
    intro r hr
    have m : r∈xs := by simp [e,hr]
    exact ⟨s.ids _ m,journey_width s.journey m⟩
  have lim := s.limit
  rw [e,List.length_append,List.length_append] at lim
  have cap := certificate good ids pr.1.2.1 clear (by omega) (segmentArc s e n)
  have add : payments f.ordinary (w++u) = payments f.ordinary w + payments f.ordinary u := by
    simp [payments]
  rw [charge_eq,show f.ordinary.unit=f.unit from rfl,Int.mul_comm] at cap
  rw [add] at pay
  simp only [owed,List.isEmpty,↓reduceIte,List.length_append,Int.natCast_add,Int.mul_add] at pay gap
  omega

end Seven.PositiveBridge.High

namespace Seven.PositiveBridge.High

abbrev ArcPrices := Path → Path → List (WholeGate.Code × Height)

def rejectGap (select : Pick) (offer : ArcPrices) (p t : Path) :=
  shut select false p t || (offer p t).any (fun x => excludeArc x.1 x.2 p t)

def pricedTree (paths : Stems) (back : Choice) (select : Pick) (offer : ArcPrices) :=
  paths.toList.all (fromStem back (rejectGap select offer) (shut select true))

theorem price_tree (ok : pricedTree paths back select offer) : ∀ xs, ¬Survives paths xs := by
  intro xs s
  refine covers s ?_ ?_ (List.all_eq_true.mp ok _ (Std.HashSet.mem_toList.mpr s.prefix20))
  · intro p t u split ne
    have shutOk := passBoth (pick:=select) s split
    have no : (offer p t).any (fun x => excludeArc x.1 x.2 p t) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨x,_,fail⟩ := List.any_eq_true.mp h
      rw [paidCap s split] at fail
      cases fail
    cases u with
    | nil => exact (ne rfl).elim
    | cons =>
      change shut select false p t = false at shutOk
      rw [rejectGap,shutOk,no]
      rfl
  · intro p t split
    exact passBoth (pick:=select) (u:=[]) s (by simpa using split)

end Seven.PositiveBridge.High

end

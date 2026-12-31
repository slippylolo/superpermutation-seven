import SevenPlus.FrontTrace
import SevenPlus.EndTrace
import SevenPlus.DirectArms

namespace Seven.Discount
open Prefix EndNames EndCost Reflection

def profit (d : Code) (a : List Row) :=
  Payment.value (Dense.price d.c.p) (states a) - (d.c.unit:Int) * units a

theorem incoming (d : Code) (p : List Row) (r : Row) (ts : List Row) (sz : sized r) :
    (cell d r).value + payment d p (r::ts) = profit d (p++[r]) := by
  have e : charged p (r::ts) = charged p [r] := by
    rw [show r::ts=[r]++ts from rfl,charged,bridge_first p [r] ts (by simp)];rfl
  have u : (units (p++[r]):Int) = (backCost p (r::ts)) + 1 := by
    have := unitsAdd p [r]
    unfold backCost
    rw [e]
    have f : units [r]=1 := by simp [units,heavies]
    omega
  rw [profit,u,Int.mul_add,Int.mul_one,payment,(stepCell d sz).2.2.1]
  simp only [states,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,Payment.valueAppend]
  omega

private theorem freeSuffix (d : Code) (h : lawful (p++r::(rs++t)))
    (a : (p++r::(rs++t)).Pairwise apart) :
    occupy d (t++p) &&& (Front.cell d r).mask = 0 := by
  rw [Front.rowMask]
  apply Fast.noMeet
  intro i hi hj
  obtain ⟨s,m,hit⟩ := occupied hi
  have sz : sized s := legalSize h (by
    rcases List.mem_append.mp m with mt|mp
    · exact List.mem_append_right _ (.tail _ (List.mem_append_right _ mt))
    · exact List.mem_append_left _ mp)
  have x := ((stepCell d (legalSize h (r:=r) (by simp))).2.1 i).mp hj
  have z := ((stepCell d sz).2.1 i).mp hit
  obtain ⟨x,v,e⟩ := List.mem_map.mp x
  obtain ⟨y,w,g⟩ := List.mem_map.mp z
  have same := Index.cId_inj (g.trans e.symm)
  subst y
  obtain ⟨_,c,dis⟩ := List.pairwise_append.mp a
  rcases List.mem_append.mp m with mt|mp
  · exact (List.pairwise_cons.mp c).1 s (List.mem_append_right _ mt) x v w
  · exact dis s mp r (.head _) x w v

private theorem travel (d : Code) (p : List Row) (s : Row) (rs t : List Row)
    (law : lawful (p++s::(rs++t))) (ap : (p++s::(rs++t)).Pairwise apart)
    (w : within (Front.graph d).fixed (occupy d ((t++p)++[s]))) :
    ∃ xs : Path, xs.length=rs.length ∧ money (Front.graph d) xs=Front.payment d (p++[s]) rs ∧
      route (Front.graph d) (Front.node s) (occupy d ((t++p)++[s])) xs := by
  induction rs generalizing p s with
  | nil => exact ⟨[],rfl,by simp [money,Front.payment,states,Payment.value],trivial⟩
  | cons r rs ih =>
    have more : (p++[s])++r::(rs++t) = p++s::((r::rs)++t) := by simp
    have l := cutLaw p _ law
    have a := (List.pairwise_append.mp ap).2.1
    have dis := (List.pairwise_cons.mp a).1 r (.head _)
    have sz := lawfulHead _ _ l.2.2
    have free := freeSuffix d (more.symm ▸ law) (more.symm ▸ ap)
    rw [←List.append_assoc] at free
    have wi := w.more (Front.cell d r).mask
    rw [←Front.occupy_add,List.append_assoc t p] at wi
    obtain ⟨xs,len,pay,way⟩ := ih (p++[s]) r (more.symm ▸ law) (more.symm ▸ ap) wi
    refine ⟨(hseam s r,Front.cell d r)::xs,by simp [len],?_,?_⟩
    · rw [money,pay,Front.payStep d l.2.1 sz]
    · refine ⟨Front.canStep d l.1 sz l.2.1 dis w free,⟨num r,(pieces sz).2.2,rfl⟩,free,?_⟩
      rw [(Front.cellFacts d r).1,←Front.occupy_add,List.append_assoc t p]; exact way

private theorem frontCap (d : Code) : (Front.graph d).limit=(d.c.cap:Int) := rfl
private theorem endCap (d : Code) : (graph d).limit=(d.c.cap:Int) := rfl

theorem forwardPays (d : Code) (check : generic (Front.graph d)=true) (ps t : List Row)
    (law : lawful (ps++t)) (ap : (ps++t).Pairwise apart)
    (w : within (Front.graph d).fixed (occupy d t)) (small : ps.length≤137) :
    profit d ps ≤ (graph d).limit := by
  cases ps with
  | nil =>
    rw [endCap]
    simp [profit,units,heavies,states,Payment.value]
  | cons s rs =>
    have sz := lawfulHead _ _ law
    have wi := w.more (Front.cell d s).mask
    rw [←Front.occupy_add] at wi
    obtain ⟨xs,len,pay,way⟩ := travel d [] s rs t law ap (by simpa using wi)
    have free : occupy d t &&& (Front.cell d s).mask=0 := by
      simpa using freeSuffix d (p:=[]) (t:=t) law ap
    have hm : xs.length≤137 := by simp only [List.length_cons] at small;omega
    have known : ∃ z<30240, (Front.graph d).rows.read z=Front.cell d s := ⟨num s,(pieces sz).2.2,rfl⟩
    have begin := restart check known w free hm (show (0:Int)≤0 by omega)
    rw [←Front.occupy_add,(Front.cellFacts d s).1] at begin
    simp only [List.append_nil,List.nil_append] at way pay
    have bound := cap check xs hm wi way begin
    rw [Int.zero_add,pay,(Front.cellFacts d s).2.2.1,(stepCell d sz).2.2.1] at bound
    have u : (units [s]:Int) = 1 := by simp [units,heavies]
    rw [endCap]
    rw [frontCap,Front.payment,Int.mul_sub,u,Int.mul_one,List.singleton_append] at bound
    rw [profit,states_cons,Payment.valueAppend]
    omega
end Seven.Discount

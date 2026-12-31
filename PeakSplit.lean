import SevenPlus.EndMatch
import RestrictedLosses
import SevenPlus.DirectArms

section

namespace Seven.Cost137
open Prefix Reflection ClassTree

private theorem light (p : List V) (h : cheap p) : path (excess 2) p=0 := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have a := h.1
      rw [path,ih h.2,excess]
      omega

def Limits (p : List V) : Prop :=
  8*(p.length:Int) ≤ 43*(openCost p+1) ∧
  5*(p.length:Int)+4*(path (excess 2) p:Int) ≤ 27*openCost p+23 ∧
  7*(p.length:Int)+12*(path (excess 2) p:Int) ≤ 38*openCost p+26

theorem bounds (h : Cuts.Partition p ss) : Limits p := by
  induction h with
  | last g =>
    have c := Losses137.single _ g
    unfold Limits;rw [light _ g.2.2]
    unfold Cuts.earning Cuts.charge at c
    omega
  | @cut x xs y ys _ g hi _ other =>
    have c := Losses137.single _ g
    unfold Cuts.earning Cuts.charge at c
    unfold Limits at other ⊢
    simp only [openCost,Cuts.pathJoin,List.length_append,light _ g.2.2] at *
    change 3 ≤ delta (finish x xs) y at hi
    have a : excess 2 (finish x xs) y = delta (finish x xs) y - 2 := rfl
    rw [a]
    omega

def Ceil (r : List Row) : Prop :=
  8*score r ≤ 7*(units r:Int)+215 ∧
  score r + 4*(heavies r:Int) ≤ (units r:Int)+23 ∧
  7*score r + 60*(heavies r:Int) ≤ 8*(units r:Int)+130

theorem caps (r : List Row) (l : lawful r) (sp : simple cls (states r)) : Ceil r := by
  cases r with
  | nil => unfold Ceil;decide
  | cons a as =>
    have ⟨h,t⟩ := rowAccounts a as l
    have nz : states (a::as) ≠ [] := by
      obtain ⟨xs,e,_⟩ := endpoints a (lawfulHead _ _ l).1
      simp [e]
    obtain ⟨ss,part⟩ := Cuts.openPartition _ nz sp
    have b := bounds part
    unfold Limits at b
    rw [h,t] at b
    unfold Ceil score
    omega

theorem endCaps (e : Eligible q rs b) : Ceil (terminal rs) := by
  have h := e.2.2.2.2.2
  have sp : simple cls (states (b++terminal rs)) := by
    rw [←h.split,h.represents];exact q.distinct
  simp only [simple,states,List.flatMap_append,List.map_append,List.nodup_append] at sp
  exact caps _ (EndNames.suffix_law h.allowed ⟨b,h.split.symm⟩) sp.2.1

theorem tall {r : List Row} (c : Ceil r) (h : 64 ≤ score r) :
    45 ≤ r.length ∧ 45 ≤ units r := by
  have z : score r = 5*((states r).length:Int)-26*units r := rfl
  have s : units r = r.length + heavies r := rfl
  unfold Ceil at c
  by_cases large : 45 ≤ r.length
  · exact ⟨large, by omega⟩
  have e : heavies r = 0 := by omega
  have u : units r = 43 ∨ units r = 44 := by omega
  rcases u with a|a <;> rw [a] at z c <;> omega
end Seven.Cost137

end

section

namespace Seven.Cost137
open ClassTree Reflection Prefix

private theorem scoreAdd (b t : List Row) : score (b++t) = (charged b t).sum + score t := by
  rw [←ticks_score,ticks_append,List.sum_append,ticks_score]

private theorem partCaps {u v t : List Row} (h : Profile q rs b) (eq : rs=u++v++t) : Ceil v := by
  have law := h.allowed
  have sp : simple cls (states rs) := by rw [h.represents]; exact q.distinct
  rw [eq,List.append_assoc] at sp law
  have l := EndNames.suffix_law law (a:=v++t) ⟨u,rfl⟩
  simp only [simple,states,List.flatMap_append,List.map_append,List.nodup_append] at sp
  exact caps v (Direct.firstLaw v t l) sp.2.1.1

def Peaks (q : Config) (rs b : List Row) : Prop :=
  let a := initial rs
  let t := terminal rs
  let n := (units t:Int)
  let s := attached q
  let d := loss q
  Ceil t ∧ Ceil a ∧ score rs ≤ score a ∧ score rs ≤ score t ∧
  ( (a.IsPrefix b ∧
     score t ≤ 26*(137-s-n-units a) ∧
     23*s+80*d+7*((score t+25)/26) ≤ 781) ∨
    (14*n ≥ 1048+s+40*d ∧
     ∃ c, c.IsPrefix t ∧ b++c=a ∧ score t ≤ score c ∧ Ceil c ∧
       (units c:Int) ≤ 2*n-137+s) )

theorem peaks (e : Eligible q rs b) : Peaks q rs b := by
  have h := e.2.2.2.2.2
  let a := initial rs
  let t := terminal rs
  have split : rs=b++t := h.split
  obtain ⟨ip,_,top⟩ := initialSpec rs (packedSizes _ h.packedRows)
  change a.IsPrefix rs at ip
  change score rs ≤ score a at top
  have last : score rs ≤ score t := (lastMinimum rs rs ⟨[],rfl⟩).1
  obtain ⟨z,pz⟩ := ip
  have ca : Ceil a := partCaps (u:=[]) (t:=z) h pz.symm
  have ct : Ceil t := endCaps e
  have whole := h.total
  have all := h.exactScore
  unfold Peaks
  refine ⟨ct,ca,top,last,?_⟩
  change (a.IsPrefix b ∧ score t ≤ 26*(137-attached q-(units t:Int)-units a) ∧
    23*attached q+80*loss q+7*((score t+25)/26) ≤ 781) ∨
    (14*(units t:Int) ≥ 1048+attached q+40*loss q ∧
      ∃ c, c.IsPrefix t ∧ b++c=a ∧ score t ≤ score c ∧ Ceil c ∧
        (units c:Int) ≤ 2*(units t:Int)-137+attached q)
  by_cases dis : a.IsPrefix b
  · left
    obtain ⟨c,frac⟩ := dis
    have size : (states a).length+(states t).length ≤ (states rs).length := by
      rw [split,←frac]
      simp only [states,List.flatMap_append,List.length_append]
      omega
    have charge : score t ≤ 26*(137-attached q-(units t:Int)-units a) := by
      unfold score at top ⊢
      omega
    have u := ca.1
    have v := ct.1
    exact ⟨⟨c,frac⟩,charge,by omega⟩
  right
  have bp : b.IsPrefix rs := ⟨t,split.symm⟩
  rcases List.prefix_or_prefix_of_prefix (show a.IsPrefix rs from ⟨z,pz⟩) bp with bad|⟨c,over⟩
  · contradiction
  have ne : c ≠ [] := by intro bad;apply dis;rw [←over,bad,List.append_nil];exact ⟨[],by simp⟩
  have eq : rs=b++c++z := by rw [over,pz]
  have same : t=c++z := List.append_cancel_left (by rw [←List.append_assoc,←eq,←split])
  have toll : charged b t=charged b c := by unfold charged;rw [same,bridge_first _ _ _ ne]
  have x := scoreAdd b c
  have y := scoreAdd b t
  rw [over] at x
  rw [←split,toll] at y
  have enough : score t ≤ score c := by omega
  have cost := unitsAdd b c
  have entire := unitsAdd b t
  rw [over] at cost
  rw [←split,toll] at entire
  have dir : units a ≤ units t := h.direction
  have cb := partCaps h eq
  have u := cb.1
  exact ⟨by omega, c, ⟨z,same.symm⟩,over,enough,cb,by omega⟩
end Seven.Cost137

end

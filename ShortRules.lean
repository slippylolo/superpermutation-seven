import ShortPay
import ShortData
import SevenPlus.WBounds

namespace Seven.Losses137
open ClassTree Required MovePrice WholeGate
set_option maxHeartbeats 1000000

private theorem choose (book : Array Code) (w : Witness) (s : Shape)
    (flag : Bool) (ok : aligned book w s) :
    w.perm < 5040 ∧ ∃ (i : Nat) (c : Code), book[i]? = some c ∧
      c.mask = image s.mask w.perm w.rev ∧ suits s c flag := by
  unfold aligned at ok
  split at ok
  next h =>
    refine ⟨h,?_⟩
    cases h1 : book[w.mixed]? <;> cases h2 : book[w.allpos]? <;>
      simp only [h1,h2,decide_eq_true_eq,Bool.false_eq_true] at ok
    next a b =>
      obtain ⟨am,bp,ap1,ap2⟩ := ok
      cases flag
      · exact ⟨_,a,h1,ap1.2.2.2.symm,ap1.1,ap1.2.1,ap1.2.2.1,am⟩
      · exact ⟨_,b,h2,ap2.2.2.2.symm,ap2.1,ap2.2.1,ap2.2.2.1,bp⟩
  next h => contradiction

private theorem deliver (ok : ready book) (extra : ∀ (i : Nat) c, book[i]? = some c → approved c = true) (cov : matched book pick)
    (s : Shape) (mem : s ∈ singles ++ pairs) (P : Rename.Perm) (a : List V)
    (anchor : ∀ c, s.mask.testBit (Index.cId c) = true ↔ hits cls (a.map (Rename.state P)) c)
    (flag : Bool) :
    ∃ (c : Code) (p : K → Nat), suits s c flag ∧ approved c = true ∧
      c.cap ≤ c.unit ∧ Payment.full p = c.total ∧ Test p a c.unit c.cap c.excess := by
  let w := pick s.mask
  have align := List.all_eq_true.mp cov s mem
  obtain ⟨sm,i,c,here,tgt,fits⟩ := choose book w s flag align
  obtain ⟨x,hx⟩ := Index.vId_surj w.perm sm
  have key : c.fixed ((a.map (Rename.state P)).map (trans x w.rev)) := by
    intro j
    rw [tgt,←hx]
    exact carried s.mask _ anchor x w.rev j
  have proof := ok i c here
  obtain ⟨cap,test⟩ := c.paid (Bool.and_eq_true_iff.mp proof).2 key
  obtain ⟨q,qsum,qd⟩ := transport_mapped x w.rev test
  obtain ⟨p,psum,pd⟩ := transport_perm P qd
  exact ⟨c,p,fits,extra i c here,cap,psum.trans (qsum.trans c.full),pd⟩

open Cuts Cuts.Early Cuts.Early.LossTest

theorem exclusion (a : Account q w ks s ell) (re : ks.Perm (fix++rest))
    (z : Shape) (hit : z ∈ singles ++ pairs) (P : Rename.Perm)
    (mask : ∀ i, z.mask.testBit (Index.cId i) = true ↔
       hits cls (fix.flatten.map (Rename.state P)) i)
    (nr : (z.rows:Int) = total openCost fix) (nm : z.pieces = fix.length) :
    budget z.pieces z.rows ks.length < s := by
  have ok : ready Tables.tableW.toArray :=
    fun _ _ e => Tables.lookup _ _ (Tables.fullyPaid _ Tables.paidW) e
  obtain ⟨c,p,matchC,check,cap,sum,test⟩ :=
    deliver ok (fun _ _ e => Tables.lookup _ _ paid e) Tables.labelsW z hit P _ mask false
  obtain ⟨pieces,rows,_,mixed⟩ := matchC
  have cost := a.cost
  have loss := a.loss
  have lo := a.restCost
  have np := a.restLoss
  have pr := (profile a).2.2
  have lt : ks.length < 17 := by omega
  have h := List.all_eq_true.mp check ks.length (List.mem_range.mpr lt)
  unfold adequate at h
  by_cases hbad : s ≤ budget z.pieces z.rows ks.length
  case neg => omega
  exfalso
  rw [pieces,rows] at hbad
  have h := of_decide_eq_true h mixed (by omega)
  have fee := Int.mul_le_mul_of_nonneg_right hbad (show 0 ≤ (c.excess:Int) by omega)
  apply shortReject a re test (by omega) (by omega) (by omega)
  rw [sum,←nm,←nr,pieces,rows]
  omega

theorem mediumRule (a : Account q w ks s ell) (mem : u ∈ ks)
    (lo : 18 ≤ openCost u) (hi : openCost u ≤ 28) (pos : 0 < score u) :
    budget 1 (openCost u).toNat ks.length < s := by
  obtain ⟨P,z,hit,m,r,_,mask⟩ := Required.medium _ (a.cut.allGood u mem) lo hi pos
  obtain ⟨l,t,eq⟩ := List.append_of_mem mem
  have re : ks.Perm ([u]++(l++t)) := by rw [eq];exact List.perm_middle
  have h := exclusion a re z (List.mem_append_left _ hit) P (by simpa using mask)
    (by simpa [total] using r) m
  rw [m,show z.rows=(openCost u).toNat by omega] at h
  exact h

theorem pairRule (a : Account q w ks s ell) (re : ks.Perm ([u,v]++rest))
    (tu : tiny u) (tv : tiny v) :
    budget 2 (openCost u + openCost v).toNat ks.length < s := by
  have gu := a.cut.allGood u (re.mem_iff.mpr (by simp))
  have gv := a.cut.allGood v (re.mem_iff.mpr (by simp))
  have perm : q.p.Perm ((u++v)++rest.flatten) := by
    simpa [a.cut.flatten,List.append_assoc] using re.flatten
  have sp := (perm.map cls).nodup_iff.mp q.distinct
  rw [List.map_append] at sp
  obtain ⟨P,z,hit,m,r,_,mask⟩ := Required.pair _ _ gu gv (List.pairwise_append.mp sp).1 tu tv
  have h := exclusion a re z (List.mem_append_right _ hit) P (by simpa using mask)
    (by simpa [total] using r) m
  rw [m,show z.rows=(openCost u + openCost v).toNat by omega] at h
  exact h
end Seven.Losses137

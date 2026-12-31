import SwapChecked
import SmallPairBook
import MediumFinal
import WideFinal

section

namespace Seven.Cost137.SmallPair
open HighLoss ShortSwap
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

open Cuts Cuts.Early Cuts.Early.LossTest Losses137

theorem reject (h : Reflection.Eligible q rs b) (three : cycleCost w=3)
    (a : Account q w ks s ell) (re : ks.Perm (fix++rest))
    (no : NearTri.disjoint fix.flatten w) (n : ks.length=2)
    (z : Shape) (hit : z ∈ singles ++ pairs) (P : Rename.Perm)
    (mask : ∀ i, z.mask.testBit (Index.cId i) = true ↔
       hits cls (fix.flatten.map (Rename.state P)) i)
    (nr : (z.rows:Int) = total openCost fix) (nm : z.pieces = fix.length)
    (small : z.pieces=1 ∧ z.score=4) (maxCost : s ≤ 1) : False := by
  have ok : ready Tables.tableW.toArray :=
    fun _ _ e => Tables.lookup _ _ (Tables.fullyPaid _ Tables.paidW) e
  have align := List.all_eq_true.mp Tables.labelsW z hit
  obtain ⟨sm,i,p,here,tgt,fit⟩ := choose _ _ _ false align
  obtain ⟨m,r,y,state⟩ := fit
  change p.mixed=true at state
  have cm : p ∈ Tables.tableW := by
    have mem := (List.mem_iff_getElem?).2 (show ∃ j, Tables.tableW[j]?=some p from ⟨i,by simpa using here⟩)
    simpa using mem
  have pay := (Bool.and_eq_true_iff.mp (ok i p here)).2
  rw [m,y] at small
  obtain ⟨x,hx⟩ := Index.vId_surj _ sm
  let rev := (Tables.pick z.mask).rev
  have key : p.fixed ((fix.flatten.map (Rename.state P)).map (MovePrice.trans x rev)) := by
    intro j
    rw [tgt,←hx]
    exact carried z.mask _ mask x rev j
  obtain ⟨lim,yes⟩ := p.paid pay key
  let v := Rename.pull P (HighLoss.undoPrice x rev (Dense.price p.p))
  have full : Payment.full v = p.total := by unfold v;rw [Rename.full_map,undoFull,p.full]
  have test : Test v fix.flatten p.unit p.cap p.excess := pullOK P (backOK x rev yes)
  have bill (B : Int) (gt : B < SmallPair.margin p)
      (credit : Payment.newValue v w ≤ (p.unit:Int)*(cycleCost w-1)+B) : False := by
    apply paidReject a re test (by omega) (by omega) (by omega) (fun _=> credit)
    rw [full,←nm,←nr,m,r,n]
    have fee := Int.mul_le_mul_of_nonneg_right maxCost (show 0≤(p.excess:Int) by omega)
    unfold SmallPair.margin Few.roomK at gt
    simp only [Int.mul_sub,Int.mul_add,Int.sub_mul] at *
    omega
  have check := List.all_eq_true.mp SmallPair.checked p cm
  simp only [SmallPair.accept,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,state,Bool.not_true,Bool.false_eq_true,false_or] at check
  rcases check with (bad | normal) | ⟨pos,pairs⟩
  · omega
  · apply bill _ normal
    have := NearTri.threePaid h a.mem three no test.2.2
    rw [three]
    omega
  · apply bill _ pos
    obtain ⟨u,z,mate,perm,_,_⟩ := SoloLoss.threeDetailed h a.mem three
    have bb : bound v fix.flatten p.unit := bound.pull P (bound.back x rev (tested p key pay pairs))
    have := bb _ _ w mate perm.symm no
    rw [three]
    omega
end Seven.Cost137.SmallPair

end

section

namespace Seven.Cost137.SmallPair
open ClassTree Cuts Cuts.Early Cuts.Early.LossTest
set_option maxHeartbeats 1000000

theorem three (h : Reflection.Eligible q rs b) (ex : Exceptional q w ks s ell)
    (cost : cycleCost w=3) (re : ks.Perm [u,v])
    (long : 29 ≤ openCost u) (pos : 0 < score u) : 7 ≤ score u := by
  have n : ks.length=2 := re.length_eq
  have a := ex.2.1
  obtain ⟨_,no,min,low⟩ := ex.2.2.2.2.2.2.2.1 cost u v re long pos
  by_cases high : 7 ≤ score u
  · exact high
  exfalso
  obtain ⟨six,one⟩ := SoloLoss.threeBound h a cost
  have sum := a.scores
  rw [show total score ks=total score [u,v] from Payment.permSum score re] at sum
  simp [total] at sum
  have vm := re.mem_iff.mpr (show v∈[u,v] by simp)
  have non := a.restLoss
  have cap := ex.2.2.2.2.2.2.2.2.1.1 v vm (by omega)
  unfold Few.RichCard.peak at cap
  have four : score v=4 := by split at cap <;> omega
  have g := a.cut.allGood v vm
  rcases Six.classify g (by omega) (by omega) with ti | med
  · unfold tiny at ti
    omega
  obtain ⟨P,z,hit,m,r,val,mask⟩ := Required.medium _ g med.1 med.2.1 med.2.2
  exact reject (fix:=[v]) (rest:=[u]) h cost a (re.trans (.swap ..))
    (by simpa using no) n z (List.mem_append_left _ hit) P
    (by simpa using mask) (by simpa [total] using r) m (by omega) (by omega)
end Seven.Cost137.SmallPair

end

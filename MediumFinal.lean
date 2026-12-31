import SharpCap
import SixPoint
import FewCore
import SixCap
import BandBound
import LargeLift
import SharpCover
import Reserve
import FewCases
import FiveCases

section

namespace Seven.Cost137.Few.RichCard
open HighLoss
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

def readyPrice (k : Nat) : Prop :=
  ∀ c ∈ Tables.tableW, c.payable=true → c.mixed=true →
    ∃ p : Code, Six.alike c p = true ∧ p.payable=true ∧ fits k p=true

def canCharge (w : List V) := 14 ≤ cycleCost w ∨ 3 ≤ cycleCost w ∧ 5 ≤ Micro.loss w

theorem exactReject (all : readyPrice k)
    (a : Account q w ks s ell) (re : ks.Perm (fix++rest))
    (light : Cuts.light w 2) (big : canCharge w) (n : 2 ≤ k ∧ k ≤ ks.length)
    (z : Shape) (hit : z ∈ singles ++ pairs) (P : Rename.Perm)
    (mask : ∀ i, z.mask.testBit (Index.cId i) = true ↔
       hits cls (fix.flatten.map (Rename.state P)) i)
    (nr : (z.rows:Int) = total openCost fix) (nm : z.pieces = fix.length)
    (maxCost : s ≤ allowed k z.pieces z.rows z.score) : False := by
  have ok : ready Tables.tableW.toArray :=
    fun _ _ e => Tables.lookup _ _ (Tables.fullyPaid _ Tables.paidW) e
  have align := List.all_eq_true.mp Tables.labelsW z hit
  obtain ⟨sm,i,c,here,tgt,fit⟩ := choose _ _ _ false align
  obtain ⟨m,r,y,state⟩ := fit
  change c.mixed=true at state
  have cm : c ∈ Tables.tableW := by
    have mem := (List.mem_iff_getElem?).2 (show ∃ j, Tables.tableW[j]?=some c from ⟨i,by simpa using here⟩)
    simpa using mem
  obtain ⟨p,same,pay,checked⟩ := all c cm (Bool.and_eq_true_iff.mp (ok i c here)).2 state
  obtain ⟨ms,rs,sc,mp⟩ := of_decide_eq_true same
  rw [ms] at tgt
  rw [rs] at r
  rw [sc] at y
  rw [mp] at m
  rw [m,r,y] at maxCost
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
  let room := roomK k p (allowed k p.pieces p.rows p.score)
  have bill (B : Int) (h : B < room)
      (credit : atMostOne cls fix.flatten w →
        Payment.newValue v w ≤ (p.unit:Int)*(cycleCost w-1)+B) : False := by
    apply paidReject a re test (by omega) (by omega) (by omega) credit
    rw [full,←nm,←nr,m,r]
    have fee := Int.mul_le_mul_of_nonneg_right maxCost (show 0≤(p.excess:Int) by omega)
    have net :=  Int.mul_nonneg (show 0≤(ks.length:Int)-(k:Int) by omega)
      (show 0≤(p.unit:Int)-p.cap by omega)
    rw [Int.mul_sub,Int.sub_mul,Int.sub_mul,Int.mul_comm (ks.length:Int) (p.unit:Int),Int.mul_comm (k:Int) (p.unit:Int)] at net
    unfold room roomK at h
    simp only [Int.mul_sub,Int.mul_add,Int.sub_mul] at *
    omega
  obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree w a.mem
  simp only [fits,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at checked
  rcases checked with (neg | plain) | ⟨pos,scan⟩
  · have := a.restCost;omega
  · exact bill _ plain (closing sp sz (by have := a.cost;omega) test (by omega) (by omega))
  · change 0 < room at pos
    have bound : cycleCost w ≤ 66 := by
      have h1 := coarse _ a.cut.allGood
      have h2 := a.charges
      have h3 := a.gains
      have h4 := a.loss
      have h5 := a.restCost
      have h6 := a.restLoss
      omega
    apply bill ((room-1).toNat:Int) (by omega)
    have ty : (14 ≤ cycleCost w ∧ 0 ≤ Micro.loss w) ∨
        (3 ≤ cycleCost w ∧ 5 ≤ Micro.loss w) := by
      rcases big with b|b
      · exact .inl ⟨b,a.loss⟩
      · exact .inr b
    have h := charged p (room-1).toNat key pay scan (cycleCost w) (Micro.loss w) ty
    exact fun one => (h.back x rev).rename P w one sp sz light (by omega) bound (by omega)

theorem notMedium (all : readyPrice k)
    (a : Account q w ks s ell) (light : Cuts.light w 2)
    (sz : canCharge w) (n : 2 ≤ k ∧ k ≤ ks.length)
    (mem : u ∈ ks) (h : medium u) (maxCost : s ≤ allowed k 1 (openCost u).toNat (score u).toNat) : False := by
  obtain ⟨P,z,hit,m,r,v,mask⟩ := Required.medium _ (a.cut.allGood u mem) h.1 h.2.1 h.2.2
  obtain ⟨l,t,eq⟩ := List.append_of_mem mem
  have re : ks.Perm ([u]++(l++t)) := by rw [eq];exact List.perm_middle
  exact exactReject all a re light sz n z (List.mem_append_left _ hit) P (by simpa using mask)
    (by simpa [total] using r) m (by rw [m,show z.rows=(openCost u).toNat by omega,show z.score=(score u).toNat by omega]; exact maxCost)

end Seven.Cost137.Few.RichCard

end

section

namespace Seven.Cost137.Few.RichCard
open WholeGate
theorem available {k : Nat} (h : k=2 ∨ k=3) : readyPrice k := by
  have v : Tables.tableW.all (accept k) = true := by
    rcases h with rfl | rfl
    · exact accepted.1
    · exact accepted.2
  intro c m pay flag
  have ok := List.all_eq_true.mp v c m
  simp only [accept,flag,Bool.not_true,Bool.false_or,Bool.or_eq_true] at ok
  rcases ok with fresh|hit
  · exact ⟨c,by simp [Six.alike],pay,fresh⟩
  · obtain ⟨p,mem,satisfies⟩ := List.any_eq_true.mp hit
    obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp satisfies
    exact ⟨p,eq,Sprint.sound p (List.all_eq_true.mp paidDeck p mem),ok⟩
end Seven.Cost137.Few.RichCard

end

section

namespace Seven.Cost137
open ClassTree Cuts Cuts.Early Cuts.Early.LossTest Few.RichCard

def shortCap (ks : Strings) (s : Int) : Prop :=
  ∀ u ∈ ks, openCost u ≤ 28 → score u ≤ 4 ∨
    (openCost u=20 ∧ score u=7 ∧ peak ks.length < s)

theorem shortCases (h : Reflection.Eligible q rs b) (a : Account q w ks s l)
    (sig : Stamp w s) (n : ks.length ≤ 3) : shortCap ks s := by
  intro u m high
  by_cases tinyScore : score u ≤ 4
  · exact .inl tinyScore
  have good := a.cut.allGood u m
  rcases Six.classify good (by omega) (by omega) with ti|med
  · unfold tiny at ti;omega
  have k : ks.length=2 ∨ ks.length=3 := by
    obtain ⟨v,z,eq⟩:=List.append_of_mem m
    have d:=a.loss
    have l:=a.restLoss
    have earn:=a.gains
    have bd:=(Few.ten good high).1
    by_cases only : ks=[u]
    · simp [total,only] at earn
      omega
    by_cases small : ks.length≤1
    · rw [eq,List.length_append,List.length_cons] at small
      have a1 : v=[] := List.length_eq_zero_iff.mp (by omega)
      have b1 : z=[] := List.length_eq_zero_iff.mp (by omega)
      simp [eq,a1,b1] at only
    · omega
  have sz : Few.RichCard.canCharge w := by
    unfold Stamp at sig
    dsimp only at sig
    unfold Few.RichCard.canCharge
    omega
  have light := (Micro.noHeavy q (Int.le_of_eq h.2.2.1) h.2.2.2.1).2 _ a.mem
  have vr := reserve a sig m
  have impossible := Few.RichCard.notMedium (Few.RichCard.available k) a light sz (by omega) m med
  have ab := med.1
  have bad : Few.RichCard.allowed ks.length 1 (openCost u).toNat (score u).toNat < s := by
    by_cases t : s ≤ Few.RichCard.allowed ks.length 1 (openCost u).toNat (score u).toNat
    · exact (impossible t).elim
    · omega
  unfold Few.RichCard.allowed at bad
  repeat' first | omega | split at bad

theorem highIfException (a : Account q w ks s l) (sig : Stamp w s) (n : ks.length ≤ 3)
    (caps : shortCap ks s) (hit : ∃ u ∈ ks, openCost u ≤ 28 ∧ 5 ≤ score u) :
    ∃ v ∈ ks, 29 ≤ openCost v ∧ 11 ≤ score v := by
  obtain ⟨u,m,r,t⟩:=hit
  have alt := caps u m r
  unfold peak at alt
  have amount := a.scores
  have min := sig.2.1
  have pos := a.restLoss
  apply Classical.byContradiction
  intro no
  have bd (v : List V) (m : v∈ks) : score v ≤ 10 := by
    by_cases long : 29 ≤ openCost v
    · by_cases high : 11 ≤ score v
      · exact (no ⟨v,m,long,high⟩).elim
      · omega
    · have := caps v m (by omega)
      omega
  obtain ⟨b,c,eq⟩:=List.append_of_mem m
  have pm : ks.Perm (u::(b++c)) := by rw [eq];exact List.perm_middle
  have top := Fifth.scoreLimit (b++c) (fun x e=>bd x (pm.mem_iff.mpr (.tail _ e)))
  have row : total score ks = score u + total score (b++c) :=
    (Payment.permSum score pm).trans (total_cons ..)
  have k : ks.length=(b++c).length+1 := pm.length_eq
  split at alt <;> omega
end Seven.Cost137

namespace Seven.Cost137
open ClassTree Cuts Cuts.Early.LossTest
def Tests (q : Config) (ks : Strings) (s : Int) :=
  shortCap ks s ∧
  ((∃ u∈ks, openCost u≤28 ∧ 5 ≤ score u) →
    ∃ v∈ks, 29 ≤ openCost v ∧ 11 ≤ score v) ∧
  (23*Reflection.attached q + 80*Reflection.loss q ≤ 760 →
    s ≤ 9 ∧ ∀ u ∈ ks, openCost u≤28 → score u ≤ 4)

theorem mediumTests (h : Reflection.Eligible q rs b) (a : Account q w ks s l)
    (sig : Stamp w s) (n : ks.length ≤ 3) : Tests q ks s := by
  have cap := shortCases h a sig n
  refine ⟨cap,highIfException a sig n cap,?_⟩
  intro small
  have z := a.restLoss
  have d := a.loss
  have o := a.restCost
  obtain ⟨ac,dl⟩ := Losses137.totals a
  have u := sig
  unfold Stamp at u
  dsimp only at u
  have wmin : 549 ≤ 23*cycleCost w+80*Micro.loss w := by omega
  have r : s ≤ 9 := by omega
  refine ⟨r,?_⟩
  intro v m low
  have x := cap v m low
  unfold Few.RichCard.peak at x
  split at x <;> omega
end Seven.Cost137

end

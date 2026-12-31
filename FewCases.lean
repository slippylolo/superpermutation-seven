import SixPoint
import FewCore
import SixCap
import BandBound
import LargeLift

section

namespace Seven.Cost137.Few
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

end Seven.Cost137.Few

end

section

namespace Seven.Cost137.Few
open ClassTree Cuts Cuts.Early Cuts.Early.LossTest

theorem ten (h : good u) (n : openCost u ≤ 28) :
    earning u ≤ 10 ∧ (earning u=10 → openCost u=27 ∧ score u=12) := by
  obtain ⟨r,eq,z,b,_,_⟩ := cheapBounds _ h.1 h.2.1 h.2.2
  have t := b (by omega)
  simp only [ShortHoles.bound] at t
  simp only [score,earning,charge,eq] at n ⊢
  repeat' split at t
  all_goals omega

theorem fail (all : readyPrice k) (a : Account q w ks s l)
    (light : Cuts.light w 2) (n : 2 ≤ k ∧ k ≤ ks.length) (sz : canCharge w)
    (nl : ∀ u ∈ ks, 29 ≤ openCost u → score u ≤ 0)
    (m : u ∈ ks) (large : 4 ≤ score u) :
    allowed k 1 (openCost u).toNat (score u).toNat < s := by
  rcases Six.classify (a.cut.allGood u m) (nl u m) (by omega) with hit|med
  · unfold tiny at hit
    omega
  by_cases hit : s ≤ allowed k 1 (openCost u).toNat (score u).toNat
  · exact (notMedium all a light sz n m med hit).elim
  · omega

theorem few (all : readyPrice k) (a : Account q w ks s l)
    (light : Cuts.light w 2) (size : k=2 ∨ k=3) (len : ks.length=k) (sz : canCharge w)
    (big : 26 ≤ cycleCost w + 4*Micro.loss w)
    (nl : ∀ u ∈ ks, 29 ≤ openCost u → score u ≤ 0) : False := by
  have earn := a.gains
  have totalScore := a.scores
  have sd := a.restCost
  have ld := a.restLoss
  have d := a.loss
  have node (u : List V) (m : u∈ks) : score u ≤ 0 ∨
      earning u ≤ 10 ∧ (earning u=10 → score u=12 ∧ (k=3 → 28 < s)) := by
    by_cases pos : score u ≤ 0
    · exact .inl pos
    have top : openCost u ≤ 28 := by
      have := nl u m
      omega
    obtain ⟨em,im⟩ := ten (a.cut.allGood u m) top
    right
    refine ⟨em,?_⟩
    intro e
    obtain ⟨r,x⟩ := im e
    refine ⟨x,?_⟩
    intro eq
    have z := fail all a light (by omega) sz nl m (by omega)
    simpa [allowed,eq,r,x] using z
  have upper (u : List V) (m : u∈ks) :
      if k = 2 then score u < s+8 else 2*score u < s+8 := by
    by_cases high : 4 ≤ score u
    · have z := fail all a light (by omega) sz nl m high
      simp only [allowed,ne_eq,not_true_eq_false,↓reduceIte] at z
      split <;> repeat' first | omega | split at z
    · split <;> omega
  match ks with
  | [u,v] =>
    have k2 : k=2 := by simpa using len.symm
    have a := node u (by simp)
    have b := node v (by simp)
    have x := upper u (by simp)
    have y := upper v (by simp)
    simp [k2,total] at x y earn totalScore
    omega
  | [u,v,t] =>
    have k3 : k=3 := by simpa using len.symm
    have a := node u (by simp)
    have b := node v (by simp)
    have c := node t (by simp)
    have x := upper u (by simp)
    have y := upper v (by simp)
    have z := upper t (by simp)
    simp [k3,total] at x y z earn totalScore
    omega
  | [] | [_] | _::_::_::_::_ => simp at len;omega
end Seven.Cost137.Few

end

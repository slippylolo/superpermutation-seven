import NearPure
import MediumFinal
import SwapChecked
import TriCardsP
import NearGate
import NearMargins
import NearSound
import NearExtra
import NearNeed
import TriCardsA
import NearCardsT
import SevenPlus.ZeroCycles
import ThreePieces
import RareLimits
import HighThree

section

namespace Seven.NearTwo
open NearTri (disjoint threePaid)
open Cuts Cuts.Early.Interval Cuts.Early.Whole Cuts.Early.LossTest ClassTree
set_option maxHeartbeats 1000000

theorem demand (ct : Account q w ks s ell)
    (mem : u ∈ ks) (count : 2 ≤ ks.length)
    (sub : within a u) (ok : Prices p a U M) (pay : Payment.newValue p w ≤ U*(cycleCost w-1)) :
    target p U M 2 0 ≤ Payment.value p u - U*openCost u := by
  obtain ⟨l,r,e⟩ := List.append_of_mem mem
  have re : ks.Perm ([u]++(l++r)) := by rw [e];exact List.perm_middle
  obtain ⟨other,perm,one⟩ := Losses137.selectKernel q ct.cut re
  have each : ∀ x ∈ other++q.ws, atMostOne cls a x := by
    intro x m i j hi si hj sj
    have only := one x m
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at only
    exact only i j (sub _ hi) si (sub _ hj) sj
  apply Int.le_of_not_gt
  intro strict
  apply ct.reject (fixed:=[u]) (other:=other) (p:=p) (U:=U) (M:=M) (eps:=0)
    (R:=openCost u) (A:=Payment.value p u)
  refine ⟨perm,by simp [total],?_,?_,?_⟩
  · intro v mv
    exact ok.test.2.1 v (ct.cut.allGood v (perm.mem_iff.mpr (List.mem_append_right _ mv)))
      (each _ (List.mem_append_left _ mv))
  · intro xs eq v mv _ _
    have vv := eq.mem_iff.mpr (.tail _ mv)
    obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree v vv
    exact Payment.attachedTest _ _ _ _ _ _ ok.scale ok.limit (by omega) ok.test.2.1 ok.test.2.2
      (each _ (List.mem_append_right _ vv)) sp sz
  · have n := perm.length_eq
    change ks.length = other.length + 1 at n
    have := ok.limit
    have le := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (other.length:Int) by omega)
      (show 0 ≤ U-M by omega)
    rw [Int.mul_sub (other.length:Int),Int.mul_comm (other.length:Int) U] at le
    rw [show (ks.length:Int)=(other.length:Int)+1 by omega]
    simp only [target,Int.mul_sub,Int.mul_add,Int.mul_zero,Int.mul_one] at *
    omega

open Prefix Reflection
private theorem pressure (h : Eligible q rs b) (ct : Account q w ks s ell)
    (three : cycleCost w=3) (no : disjoint u w)
    (mem : u ∈ ks) (count : 2 ≤ ks.length)
    (sub : within a u) (ok : Prices p a U M) :
    target p U M 2 0 ≤ Payment.value p u - U*openCost u := by
  have paid := threePaid h ct.mem three (fun _ t=>no _ (sub _ t)) ok.test.2.2
  have := ok.limit
  have cap : Payment.newValue p w ≤ U*(cycleCost w-1) := by rw [three];omega
  simpa using demand ct mem count sub ok cap
private theorem needed (h : Eligible q rs b) (ct : Account q cw ks s ell)
    (three : cycleCost cw=3) (no : disjoint u cw)
    (mem : u ∈ ks) (count : 2 ≤ ks.length) (v : Dense.Valid w) (repr : states w = u)
    (cost : openCost u = w.length) (dir : z=w ∨ z=Dense.back w) :
    Cuts.Early.Interval.Required 2 z := by
  intro p a U M sub ok
  rcases dir with E|E
  · rw [E,repr] at sub
    simpa [E,Cuts.Early.Interval.surplus,repr,cost] using pressure h ct three no mem count sub ok
  · rw [E,Dense.states_back v.sizes,repr] at sub
    change within a (flip u) at sub
    have backSub : within (flip a) u := by
      intro i hi
      have t := sub _ ((hit_flip _ _).mp hi)
      simpa [hit_flip] using t
    have backTest : Prices (MovePrice.reflected p) (flip a) U M := by
      refine ⟨ok.scale,ok.limit,MovePrice.transport_flip ?_⟩
      exact ok.test.replace (by simp [hit_flip])
    have paid := pressure h ct three no mem count backSub backTest
    rw [target,MovePrice.full_flip,MovePrice.value_flip,cost] at paid
    rw [E,Cuts.Early.Interval.surplus,Dense.states_back v.sizes,repr,Dense.back_length]
    exact paid
theorem threeTouch (h : Eligible q rs b) (a : Account q cyc ks s ell)
    (three : cycleCost cyc=3) (count : 2 ≤ ks.length) (mem : u ∈ ks)
    (lo : 29 ≤ openCost u) (pos : 0 < Cuts.score u) : ∃ i, hits cls u i ∧ hits cls cyc i := by
  by_cases hit : ∃ i, hits cls u i ∧ hits cls cyc i
  · exact hit
  have no : disjoint u cyc := fun i a b => hit ⟨i,a,b⟩
  have hi : openCost u ≤ 136 := by
    have h := (Cuts.Early.feasible _ a.cut.allGood).2 _ mem
    have := a.charges
    have := a.cost
    have := a.restCost
    change openCost u+1 ≤ Cuts.total Cuts.charge ks at h
    omega
  obtain ⟨w,z,l,f,b,t,v,repr,cost,drift,d⟩ :=
    Ends.goodEnds u (a.cut.allGood u mem) (by omega) (by omega)
  have sz := d.sameLength
  have same := d.sameDrift
  have mass : (states z).length = u.length := by
    unfold Ends.D at same
    rw [repr] at same
    omega
  have c : Case 2 z l f b t :=
    ⟨d.valid,d.cuts,d.longer,by omega,by omega,.inr ⟨rfl,by omega⟩⟩
  exact (Cuts.Early.Interval.rejectCase (longOfNormal Tables.longEnds) Tables.shortEnds c d.cases
    (needed h a three no mem count v repr cost d.direction)).elim

theorem onlyLong (h : Eligible q rs b) (ct : Account q w ks s ell)
    (three : cycleCost w=3) (count : 2 ≤ ks.length) (perm : ks.Perm (u::rest))
    (long : 29 ≤ openCost u) (pos : 0 < Cuts.score u) : disjoint rest.flatten w := by
  obtain ⟨i,a,b⟩ := threeTouch h ct three count (perm.mem_iff.mpr (.head _)) long pos
  have one := (Payment.rerootBound (fun _=>0) q.p q.ws q.tree q.p q.ws (.refl _)).2 w ct.mem
  have join : (u++rest.flatten).Perm q.p := by
    rw [←ct.cut.flatten]; exact perm.symm.flatten
  have re := join.map cls
  rw [List.map_append] at re
  have sep := (List.nodup_append.mp (re.nodup_iff.mpr q.distinct)).2.2
  intro j c d
  exact sep _ a _ c (one i j (re.mem_iff.mp (List.mem_append_left _ a)) b
    (re.mem_iff.mp (List.mem_append_right _ c)) d)
end Seven.NearTwo

end

section

namespace Seven.Cost137
open ClassTree Prefix Reflection Cuts.Early.LossTest

def TouchPair (w : List V) (ks : Cuts.Strings) :=
  ∀ u v, ks.Perm [u,v] → 29 ≤ openCost u → 0 < Cuts.score u →
   (∃ i, hits cls u i ∧ hits cls w i) ∧ NearTri.disjoint v w ∧
   6 ≤ Cuts.score u ∧ (29 ≤ openCost v → Cuts.score v ≤ 0 ∧ 10 ≤ Cuts.score u)

theorem pairIsolation (h : Eligible q rs b) (a : Account q w ks s ell)
    (tests : Tests q ks s) (three : cycleCost w = 3) : TouchPair w ks := by
  intro u v perm long pos
  have n : ks.length = 2 := perm.length_eq
  have um : u ∈ ks := perm.mem_iff.mpr (by simp)
  have vm : v ∈ ks := perm.mem_iff.mpr (by simp)
  have only : NearTri.disjoint v w := by
    simpa using NearTwo.onlyLong h a three (by omega) perm long pos
  obtain ⟨six,one⟩ := SoloLoss.threeBound h a three
  have total := a.scores
  have non := a.restLoss
  have sum : Cuts.total Cuts.score ks = Cuts.score u + Cuts.score v := by
    calc
      _ = Cuts.total Cuts.score [u,v] := Payment.permSum _ perm
      _ = _ := by simp [Cuts.total]
  have high (hi : 29 ≤ openCost v) : Cuts.score v ≤ 0 ∧ 10 ≤ Cuts.score u := by
    by_cases xp : 0 < Cuts.score v
    · obtain ⟨i,m,p⟩ := NearTwo.threeTouch h a three (by omega) vm hi xp
      exact (only i m p).elim
    · omega
  refine ⟨NearTwo.threeTouch h a three (by omega) um long pos,only,?_,high⟩
  by_cases big : 29 ≤ openCost v
  · have := high big;omega
  rcases tests.1 v vm (by omega) with low|⟨_,sev,budget⟩
  · omega
  simp [Few.RichCard.peak,n] at budget
  omega
end Seven.Cost137

end

section

namespace Seven.Cost137.ShortSwap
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

theorem reject (h : Reflection.Eligible q rs b) (three : cycleCost w=3)
    (a : Account q w ks s ell) (re : ks.Perm (fix++rest))
    (no : NearTri.disjoint fix.flatten w) (n : ks.length=3)
    (z : Shape) (hit : z ∈ singles ++ pairs) (P : Rename.Perm)
    (mask : ∀ i, z.mask.testBit (Index.cId i) = true ↔
       hits cls (fix.flatten.map (Rename.state P)) i)
    (nr : (z.rows:Int) = total openCost fix) (nm : z.pieces = fix.length)
    (small : z.pieces=1 → z.score ≤ 4) (maxCost : s ≤ budget z.pieces z.score) : False := by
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
  rw [m,y] at maxCost small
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
  have bill (B : Int) (gt : B < margin p)
      (credit : Payment.newValue v w ≤ (p.unit:Int)*(cycleCost w-1)+B) : False := by
    apply paidReject a re test (by omega) (by omega) (by omega) (fun _=> credit)
    rw [full,←nm,←nr,m,r,n]
    have fee := Int.mul_le_mul_of_nonneg_right maxCost (show 0≤(p.excess:Int) by omega)
    unfold margin Few.roomK at gt
    simp only [Int.mul_sub,Int.mul_add,Int.sub_mul] at *
    omega
  have check := List.all_eq_true.mp checked p cm
  simp only [accept,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,state,Bool.not_true,Bool.false_eq_true,false_or] at check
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
end Seven.Cost137.ShortSwap

end

section

namespace Seven.Cost137.ShortSwap
open ClassTree Cuts Cuts.Early Cuts.Early.LossTest
set_option maxHeartbeats 1800000

theorem longScore (h : Reflection.Eligible q rs b) (a : Account q w ks s ell)
    (three : cycleCost w=3) (six : Micro.loss w=6) (one : 1 ≤ s)
    (n : ks.length=3) (mem : u ∈ ks) (long : 29 ≤ openCost u)
    (pos : 0 < score u) : 7 ≤ score u := by
  by_cases high : 7 ≤ score u
  · exact high
  exfalso
  have sig : Stamp w s := by unfold Stamp;dsimp only;omega
  have cap := shortCases h a sig (by omega)
  obtain ⟨x,y,eq⟩ := List.append_of_mem mem
  have re : ks.Perm (u::(x++y)) := by rw [eq];exact List.perm_middle
  generalize x++y=rest at re
  have len := re.length_eq
  have no := NearTri.onlyLong h a three (by omega) re long pos
  have bd (v : List V) (m : v ∈ rest) :
      score v ≤ 0 ∨ (score v=7 ∧ 14<s) ∨ tiny v ∨
      (score v ≤ 4 ∧ score v < s ∧ (score v=4 → 5<s)) := by
    by_cases p : score v ≤ 0
    · exact .inl p
    have vm := re.mem_iff.mpr (.tail _ m)
    have dv : NearTri.disjoint v w := by
      intro i hit
      obtain ⟨j,jm,rfl⟩ := List.mem_map.mp hit
      exact no _ (List.mem_map.mpr ⟨j,List.mem_flatten.mpr ⟨v,m,jm⟩,rfl⟩)
    have lo : openCost v ≤ 28 := by
      by_cases t : 29 ≤ openCost v
      · obtain ⟨i,l,r⟩ := NearTri.threeTouch h a three (by omega) vm t (by omega)
        exact (dv i l r).elim
      · omega
    rcases cap v vm lo with c|c
    rotate_left
    · unfold Few.RichCard.peak at c
      split at c <;> omega
    have g := a.cut.allGood v vm
    rcases Six.classify g (by omega) (by omega) with t|med
    · exact .inr (.inr (.inl t))
    obtain ⟨P,z,hit,pieces,r,val,mask⟩ := Required.medium _ g med.1 med.2.1 med.2.2
    obtain ⟨f,t,e⟩ := List.append_of_mem vm
    have perm : ks.Perm ([v]++(f++t)) := by rw [e];exact List.perm_middle
    have bad : ¬ s ≤ budget z.pieces z.score :=
      reject h three a perm (by simpa using dv) n z (List.mem_append_left _ hit) P
        (by simpa using mask) (by simpa [total] using r) pieces (by omega)
    unfold budget at bad
    split at bad <;> first | omega | (split at bad <;> omega)
  match rest with
  | [v,t] =>
    have b1 := bd v (by simp)
    have b2 := bd t (by simp)
    have totalScore := a.scores
    rw [show total score ks=total score [u,v,t] from Payment.permSum score re] at totalScore
    simp [total] at totalScore
    have cost := a.restLoss
    have both : tiny v ∧ tiny t := by
      unfold tiny at *
      omega
    have pm : ks.Perm ([v,t]++[u]) := re.trans (List.perm_append_comm (l₁:=[u]) (l₂:=[v,t]))
    have gu := a.cut.allGood v (pm.mem_iff.mpr (by simp))
    have gv := a.cut.allGood t (pm.mem_iff.mpr (by simp))
    have perm : q.p.Perm ((v++t)++u) := by
      simpa [a.cut.flatten,List.append_assoc] using pm.flatten
    have sp := (perm.map cls).nodup_iff.mp q.distinct
    rw [List.map_append] at sp
    obtain ⟨P,z,hit,m,r,val,mask⟩ := Required.pair _ _ gu gv (List.pairwise_append.mp sp).1 both.1 both.2
    exact reject (fix:=[v,t]) (rest:=[u]) h three a pm no n z
      (List.mem_append_right _ hit) P (by simpa using mask) (by simpa [total] using r) m
      (by omega) (by simp [budget,m];omega)
  | [] | [_] | _::_::_::_ => simp at len;omega
end Seven.Cost137.ShortSwap

end

section

namespace Seven.NearTri
open ClassTree Prefix Dense Cuts.Early.Interval BridgePrice

def enough (k : Nat) (l m r : List Row) :=
  ∃ p U M, Prices p (states l ++ states r) U M ∧ bonus p (states l ++ states r) U M ∧
    surplus p U m < target p U M k (l.length + r.length)

def shortEnds := ∀ k z l f b r m, Case k z l f b r → r.length ≤ 20 →
  Ends.Bridge z l f b r m → enough k l m r

private theorem renameCheap (P : Rename.Perm)
    (h : enough k (permute P l) (permute P m) (permute P r)) : enough k l m r := by
  obtain ⟨p,U,M,ok,cap,s⟩ := h
  rw [Rename.states_map,Rename.states_map,←List.map_append] at ok cap
  refine ⟨Rename.pull P p,U,M,ok.rename P,bonusRename P cap,?_⟩
  simpa [surplus,target,permute,Rename.full_map,Rename.value_map] using s

private theorem flipCheap (vl : Dense.Sizes l) (vm : Dense.Sizes m) (vr : Dense.Sizes r)
    (h : enough k (Dense.back r) (Dense.back m) (Dense.back l)) : enough k l m r := by
  obtain ⟨p,U,M,ok,cap,s⟩ := h
  rw [Dense.states_back vl,Dense.states_back vr] at ok cap
  have fixed : MovePrice.Test p (Reflection.flip (states l ++ states r)) U M 0 := by
    unfold Reflection.flip
    rw [List.reverse_append,List.map_append]
    exact ok.test
  have extra : bonus p (Reflection.flip (states l ++ states r)) U M := by
    unfold Reflection.flip
    rw [List.reverse_append,List.map_append]
    exact cap
  refine ⟨MovePrice.reflected p,U,M,⟨ok.scale,ok.limit,MovePrice.transport_flip fixed⟩,
    reflect extra,?_⟩
  rw [surplus,MovePrice.value_flip,target,MovePrice.full_flip]
  rw [surplus,Dense.states_back vm,Dense.back_length,Dense.back_length,Dense.back_length,
      Nat.add_comm r.length] at s
  exact s
private theorem passCheap (c : WholeGate.Code) (dir : Bool)
    (con : Pairs.Connect a m b) (hp : Profile k a m b)
    (e : Pairs.raw a = Pairs.left z.a) (f : Pairs.raw b = Pairs.right z.b z.k)
    (ok : c.payable = true) (cap : screen c) (yes : gate z c dir = true) :
    enough k a m b := by
  simp only [gate,Bool.and_eq_true,beq_iff_eq,←e,←f] at yes
  obtain ⟨⟨eps,mask⟩,yes⟩ := yes
  have sz : Sizes (a++b) := by
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact con.parts.1.sizes r h
    · exact con.parts.2.2.sizes r h
  have fixed : c.fixed (states a ++ states b) := by
    intro i
    rw [mask,←Pairs.raw_append,fixedBits sz]
    simp only [states,List.flatMap_append]
  obtain ⟨limit,paid⟩ := c.paid ok fixed
  rw [eps] at paid
  have prices : Prices (price c.p) (states a ++ states b) c.unit c.cap :=
    ⟨by omega,by omega,paid⟩
  refine ⟨price c.p,c.unit,c.cap,prices,ofScreen c cap fixed ok prices,?_⟩
  rw [←c.full] at yes
  exact sound c.p dir con hp prices (by omega) yes

def BoundedPairs := ∀ i ∈ Pairs.approved, ∃ (c : WholeGate.Code) (dir : Bool),
    c.payable = true ∧ screen c ∧ gate (Pairs.decode i) c dir = true

theorem placedCheap (all : BoundedPairs) (h : Pairs.PricedPlacement a m b π z)
    (hp : Profile k a m b) : enough k a m b := by
  obtain ⟨c,d,ok,cap,g⟩ := all _ h.passed
  rw [Pairs.decode_eligible h.inScope] at g
  exact renameCheap π (passCheap c d h.connected (hp.renamed π) h.head h.tail ok cap g)

theorem verifyBridges (tip : Pairs.tipCheck = true) (pre : Pairs.testAll Pairs.active = true)
    (all : BoundedPairs) : shortEnds := by
  intro k z l f b r m h _ sep
  have hi : 22 ≤ Ends.D z := by have := h.mode; omega
  have hp := profileCase h sep
  rcases Pairs.reduce tip pre h.cuts sep h.valid hi with ⟨π,q,p⟩ | ⟨π,q,p⟩
  · exact placedCheap all p hp
  · obtain ⟨a,x,c⟩ := (Pairs.Connect.fromBridge h.cuts sep h.valid hi).parts
    exact flipCheap a.sizes x.sizes c.sizes (placedCheap all p hp.mirrored)

private theorem bounded (cs : List WholeGate.Code)
    (all : cs.all WholeGate.Code.payable = true)
    (pass : cs.all (fun c => BridgePrice.gate (Pairs.decode c.score) c c.mixed) = true)
    (eq : cs.map WholeGate.Code.score = Pairs.approved)
    (caps : ∀ c ∈ cs, screen c) : shortEnds := by
  apply verifyBridges Pairs.tipSuccess Pairs.successful
  intro i h
  rw [←eq, List.mem_map] at h
  obtain ⟨c,mc,rfl⟩ := h
  exact ⟨c,c.mixed,List.all_eq_true.mp all c mc,caps c mc,
    List.all_eq_true.mp pass c mc⟩

theorem shortPass : shortEnds :=
  bounded Tables.tableP (Tables.paid _ Tables.paidP) Tables.joinsP Tables.labelsP (by
    intro c m
    exact ⟨_,List.all_eq_true.mp LowTri.paidP c m⟩)
end Seven.NearTri

end

section

namespace Seven.NearTri
open Prefix Dense WholeGate ClassTree LowLoss Cuts.Early.Interval
set_option maxHeartbeats 900000

def Shapes (w : List V) :=
  cycleCost w=11 ∧ w.length=48 ∨ cycleCost w=14 ∧ w.length=68

theorem support (c : Code) (fixed : c.fixed a) (priceOK : c.payable=true)
    (prices : Prices (price c.p) a c.unit c.cap)
    (one : atMostOne cls a w) (v : Qual w) (pair : Shapes w)
    (good : Near.checkUpTo c 13 (matchAt c)=true) :
    credit (price c.p) c.unit c.cap 0 w ∨
      credit (price c.p) c.unit c.cap (rise c.pieces) w ∧ seenMask c w := by
  have lim := prices.limit
  unfold Shapes at pair
  have le : Payment.newValue (price c.p) w ≤ Payment.value (price c.p) w := by
    unfold Payment.newValue;omega
  by_cases hot : 0 ≤ Payment.value (price c.p) w - (c.unit:Int)*(cycleCost w-1)
  case neg => left; unfold credit; omega
  obtain ⟨m,seen,pay⟩ := Near.checkUpTo_core c (Band.zeroHits c priceOK fixed) good
    v.sp v.size v.light one (by omega) (by omega) hot
  simp only [matchAt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at pay
  rcases pay with (no|yes)|⟨plus,test⟩
  · omega
  · left; unfold credit; omega
  right
  refine ⟨by unfold credit; omega,?_⟩
  intro i
  have hi := Index.cId_lt i
  have b := List.all_eq_true.mp test (Index.cId i) (List.mem_range.mpr hi)
  rw [beq_iff_eq,Near.bit _ _ hi] at b
  rw [b,seen]

theorem winning (c : Code) (ready : Lead.Ready rec b a e)
    (v : Case 2 z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (m : c.mask=rec.mask) (len : c.rows=rec.size)
    (prices : Prices (price c.p) (states a) c.unit c.cap)
    (one : atMostOne cls (states z) w)
    (valid : LongScan.valid c rec=true)
    (pass : credit (price c.p) c.unit c.cap 0 w ∨
      credit (price c.p) c.unit c.cap (rise c.pieces) w ∧ seenMask c w ∧ rerun c rec=true) :
    hand w b a e := by
  have vv := v.cuts.right ▸ v.valid
  have base := standardMargins c ready m vv prices
  rcases pass with alone|⟨paid,seen,more⟩
  · refine ⟨_,_,_,0,prices,alone,?_⟩
    rw [Int.add_zero,←LongScan.cashF,←LongScan.cashF,target,c.full,ready.rows,←len]
    exact LongScan.validAny c ready v large len base valid
  simp only [rerun,Bool.and_eq_true] at more
  have mg := widerMargins c vv base (LongScan.fix_of_ready c ready m) seen more.1.1
    (v.cuts.right ▸ one)
  have checked := LongScan.validAny (wide c) ready v large len mg more.2
  refine ⟨_,_,_,_,prices,paid,?_⟩
  rw [←LongScan.cashF,←LongScan.cashF,target,c.full,ready.rows,←len]
  change LongScan.cash c false b+LongScan.cash c false e+(rise c.pieces:Int) < LongScan.target c 2
  change LongScan.cash c false b + LongScan.cash c false e < LongScan.target (wide c) 2 at checked
  unfold LongScan.target at checked ⊢
  rw [show (wide c).total = c.total from rfl] at checked
  simp only [wide,Int.natCast_add] at checked
  omega
end Seven.NearTri

end

section

namespace Seven.NearTri
open ClassTree Dense WholeGate Prefix Cuts.Early.Interval
set_option maxHeartbeats 1000000

def Control := ∀ c ∈ Tables.allPaths, ∃ skip pick,
  LowTri.screenWith skip pick c = true ∧
  (∀ x ∈ skip, c.pieces ∈ special ∧ (x=(11,8) ∨ x=(14,3)))

theorem normal (paid : Control) (v : Qual w) (one : atMostOne cls (states z) w)
    (h : Case 2 z l f b t) (sz : 21 ≤ t.length)
    (first : ∀ r rs, t=r::rs → Index.vId r.1 = 0) :
    ∃ a e, t=a++e ∧ hand w b a e := by
  obtain ⟨i,rec,a,e,find,rfl,ready⟩ := Lead.anchor _ Lead.ok.2 h sz first
  have small : i < Lead.records.size := by
    by_cases yes : i < Lead.records.size
    · exact yes
    · simp [yes] at find
  have mem : i ∈ Tables.allPaths.map Code.pieces :=
    Tables.labelsA ▸ (List.mem_range.mpr small)
  obtain ⟨c,mc,idx⟩ := List.mem_map.mp mem
  have paths : Tables.allPaths.all Tables.paths = true :=
    Tables.allBoth _ _ _ Tables.pathsA Tables.pathsT
  have all : Tables.allPaths.all Code.payable = true :=
    Tables.paid _ (Tables.allBoth _ _ _ Tables.paidA Tables.paidT)
  have yes := List.all_eq_true.mp paths c mc
  simp only [Tables.paths,Tables.whichPath,idx,find,Bool.and_eq_true,decide_eq_true_eq] at yes
  have pay := List.all_eq_true.mp all c mc
  have fixed := LongScan.fix_of_ready c ready yes.1.2.2
  obtain ⟨lim,test⟩ := c.paid pay fixed
  rw [yes.1.1] at test
  have prices : Prices (price c.p) (states a) c.unit c.cap := ⟨by omega,by omega,test⟩
  have share : atMostOne cls (states a) w := by
    rw [h.cuts.right] at one
    have sub : ∀ i, hits cls (states a) i → hits cls (states (b++(a++e))) i := by
      simp only [hits,states,List.flatMap_append,List.map_append,List.mem_append]
      exact fun _ hi => .inr (.inl hi)
    exact fun i j a u b y => one i j (sub i a) u (sub j b) y
  refine ⟨a,e,rfl,winning c ready h sz yes.1.2.2 yes.1.2.1 prices one yes.2 ?_⟩
  obtain ⟨skip,pick,pass,allowed⟩ := paid c mc
  by_cases missed : ((cycleCost w).toNat,(Micro.loss w).toNat) ∈ skip
  case neg =>
    left
    unfold credit
    rw [Int.add_zero]
    exact screened c pass fixed pay prices w share v.sp v.size v.light v.applies v.loss v.hi missed
  obtain ⟨inside,type⟩ := allowed _ missed
  have pair : Shapes w := by
    unfold Shapes
    simp only [Prod.mk.injEq,Micro.loss] at type
    omega
  have ok := List.all_eq_true.mp extras c mc
  rw [extra,ite_eq_left inside,idx,find] at ok
  have supportCheck := ok
  simp only [rerun,Bool.and_eq_true] at supportCheck
  rcases support c fixed pay prices share v pair supportCheck.1.2 with cheap|⟨expensive,marks⟩
  · exact .inl cheap
  · exact .inr ⟨expensive,marks,ok⟩

theorem rename (P : Rename.Perm)
    (h : hand (w.map (Rename.state P)) (permute P b) (permute P a) (permute P e)) : hand w b a e := by
  obtain ⟨p,U,M,t,ok,plus,s⟩ := h
  rw [Rename.states_map] at ok
  refine ⟨Rename.pull P p,U,M,t,ok.rename P,?_,?_⟩
  · simpa [credit,Rename.newValue_map] using plus
  · simpa [surplus,target,permute,Rename.full_map,Rename.value_map] using s

private theorem undo (P : Rename.Perm) (e : permute P w = a++b) :
    w = permute P.symm a ++ permute P.symm b := by
  have := congrArg (List.map (Rename.row P.symm)) e
  simpa only [permute,Rename.rows_left,List.map_append] using this

theorem arms (paid : Control) (v : Qual w) (one : atMostOne cls (states z) w) (c : Case 2 z l f b t) (long : Ends.Long t) :
    ∃ a e, t=a++e ∧ hand w b a e := by
  have len := long.1
  cases t with
  | nil => simp at len
  | cons x xs =>
    let P := Rename.normalize x.1
    have start : ∀ y ys, permute P (x::xs) = y::ys → Index.vId y.1 = 0 := by
      intro y ys e
      have eq := (List.cons.inj e).1
      rw [←eq]
      exact Index.vId_zero _ (Rename.normalized x.1)
    have only : atMostOne cls (states (permute P z)) (w.map (Rename.state P)) := by
      rw [Rename.states_map]; exact Rename.one_map P one
    obtain ⟨a,e,split,ok⟩ := normal paid (v.move P) only (c.rename P) (by simpa [permute] using len) start
    refine ⟨permute P.symm a,permute P.symm e,undo P split,rename P ?_⟩
    simpa [permute,List.map_map,Function.comp_def] using ok
end Seven.NearTri

end

section

namespace Seven.NearTri
open Prefix Cuts.Early.Interval Cuts.Early.LossTest Cuts.Early.Whole ClassTree
private theorem target_add (p : K → Nat) (U M : Int) (k R : Nat) :
    target p U M k R = target p U M k 0 + U*(R:Int) := by
  simp only [target,Int.mul_sub,Int.natCast_zero,Int.mul_zero]; omega

theorem noArms (need : Required w (b++a++e)) : ¬ hand w b a e := by
  rintro ⟨p,U,M,t,ok,extra,strict⟩
  have sub : within (states a) (states (b++a++e)) := by
    simp only [within,hits,states,List.flatMap_append,List.map_append,List.mem_append]
    exact fun _ hi => .inl (.inr hi)
  have wanted := need _ _ _ _ _ sub ok extra
  rw [surplusAdd,surplusAdd] at wanted
  have fixed : surplus p U a = - (U*(a.length:Int)) := by
    rw [surplus,Payment.zeroValue p _ ok.test.1,Int.zero_sub]
  rw [fixed] at wanted
  rw [target_add] at strict
  omega

theorem noBridge (v : Qual w) (one : atMostOne cls (states (l++m++r)) w) (need : Required w (l++m++r)) : ¬ enough 2 l m r := by
  rintro ⟨p,U,M,ok,extra,strict⟩
  have sub : within (states l ++ states r) (states (l++m++r)) := by
    simp only [within,hits,states,List.flatMap_append,List.map_append,List.mem_append]
    exact fun _ hi => hi.imp_left Or.inl
  have cap : credit p U M 0 w := by
    unfold credit
    rw [Int.add_zero]
    exact extra w (fun i j hi wi hj wj => one i j (sub i hi) wi (sub j hj) wj)
      v.sp v.size v.light v.applies v.loss v.hi
  have wanted := need _ _ _ _ _ sub ok cap
  rw [surplusAdd,surplusAdd] at wanted
  have fixed := Payment.zeroValue p _ ok.test.1
  rw [Payment.valueAppend] at fixed
  rw [target_add,Int.natCast_add,Int.mul_add] at strict
  unfold surplus at wanted strict
  omega

theorem rejectCase (paid : Control) (c : Case 2 z l f b t)
    (cases : Ends.Long t ∨ (t.length ≤ 20 ∧ ∃ m, Ends.Bridge z l f b t m))
    (need : ∃ x, Qual x ∧ atMostOne cls (states z) x ∧ Required x z) : False := by
  obtain ⟨w,v,one,need⟩ := need
  rcases cases with long|⟨short,m,j⟩
  · obtain ⟨a,e,split,pass⟩ := arms paid v one c long
    rw [c.cuts.right,split,←List.append_assoc] at need
    exact noArms need pass
  · rw [(j.parts c.cuts c.valid).1] at need one
    exact noBridge v one need (shortPass _ _ _ _ _ _ _ c short j)

theorem rejectAt (paid : Control) (a : Account q cyc ks s ell) (light : Cuts.light cyc 2) (heavy : Applies cyc)
    (count : 3 ≤ ks.length) (mem : u ∈ ks) (lo : 29 ≤ openCost u) :
    Cuts.score u ≤ 0 := by
  by_cases pos : 0 < Cuts.score u
  case neg => omega
  have hi : openCost u ≤ 136 := by
    have h := (Cuts.Early.feasible _ a.cut.allGood).2 _ mem
    have := a.charges
    have := a.cost
    have := a.restCost
    change openCost u+1 ≤ Cuts.total Cuts.charge ks at h
    omega
  obtain ⟨w,z,l,f,b,t,v,repr,cost,drift,d⟩ :=
    Ends.goodEnds u (a.cut.allGood u mem) (by omega) (by omega)
  have sz := d.sameLength
  have same := d.sameDrift
  have mass : (states z).length = u.length := by
    unfold Ends.D at same
    rw [repr] at same
    omega
  have c : Case 2 z l f b t :=
    ⟨d.valid,d.cuts,d.longer,by omega,by omega,.inr ⟨rfl,by omega⟩⟩
  exact (rejectCase paid c d.cases (required a light heavy mem count v repr cost d.direction)).elim

end Seven.NearTri

end

section

namespace Seven.NearTri
open ClassTree Prefix Reflection Cuts.Early.LossTest

theorem control : Control := by
  intro c mc
  rcases List.mem_append.mp mc with a|t
  · refine ⟨_,_,List.all_eq_true.mp LowTri.paidA c a,?_⟩
    intro x hx
    simp only [LowTri.skipAtA,LowTri.skipA] at hx
    unfold special
    split at hx <;> grind
  · refine ⟨_,_,List.all_eq_true.mp LowTri.paidNearT c t,?_⟩
    intro x hx
    simp only [LowTri.skipAtT] at hx
    unfold special
    grind

theorem rejectBad (h : Eligible q rs b) (a : Account q w ks s ell)
    (bad : ¬ Micro.smallProfile w) (count : 3 ≤ ks.length)
    (lo : 4 ≤ cycleCost w)
    (mem : u ∈ ks) (long : 29 ≤ openCost u) : Cuts.score u ≤ 0 := by
  have lim := Int.le_of_eq h.2.2.1
  have lb := h.2.2.2.1
  have light := (Micro.noHeavy q lim lb).2 w a.mem
  apply rejectAt control a light _ count mem long
  by_cases high : 5 ≤ Micro.loss w
  · exact .inr ⟨lo,high⟩
  rcases ZeroLoss.alternatives q lim lb a.mem (by omega) a.loss (by omega) with large|small
  · exact .inl large.1
  · exact (bad (by unfold Micro.smallProfile;omega)).elim
end Seven.NearTri

end

section

namespace Seven.Cost137
open ClassTree Prefix Reflection Cuts.Early.LossTest

theorem twoPieces (h : Eligible q rs b) (a : Account q w ks s ell)
    (bad : ¬ Micro.smallProfile w) (sig : Stamp w s)
    (n : ks.length ≤ 3) (pos : LongPositive ks) : ks.length ≤ 2 := by
  unfold Stamp at sig
  dsimp only at sig
  by_cases few : ks.length ≤ 2
  · exact few
  obtain ⟨u,mem,long,high⟩ := pos
  by_cases three : cycleCost w=3
  · obtain ⟨six,one⟩ := SoloLoss.threeBound h a three
    have bottom := ShortSwap.longScore h a three six one (by omega) mem long high
    have top := LowHigh.rejectThree h a three (by omega) mem long
    omega
  · have top := NearTri.rejectBad h a bad (by omega) (by omega) mem long
    omega
end Seven.Cost137

end

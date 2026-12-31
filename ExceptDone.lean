import ExceptGoals
import ExceptDeckA
import ExceptDeckB
import ExceptRevised
import NearSound
import EndCheck
import SevenPlus.IntervalMove
import EndCards
import SevenPlus.PBounds
import SmallPairThree
import ExceptCase
import ShortPay
import ExceptPlan
import WideFinal
import ExceptSwap
import ExceptFusedOK
import LowBackup
import PlusBridges
import ExceptPairs
import LowTable

section

namespace Seven.Except

theorem normal : Normal := by
  intro c m
  by_cases low : c.pieces < 11000
  · have pass := List.all_eq_true.mp deckA c m
    have outside : ¬11000 ≤ c.pieces := by omega
    simp only [testA, outside, decide_false, Bool.false_or] at pass
    refine ⟨_,_,pass,?_⟩
    intro x hit r e
    exact help covered (List.mem_append_left litB (show x∈litA from hit)) e
  · have pass := List.all_eq_true.mp deckB c m
    simp only [testB, low, decide_false, Bool.false_or] at pass
    refine ⟨_,_,pass,?_⟩
    intro x hit r e
    exact help covered (List.mem_append_right litA (show x∈litB from hit)) e
end Seven.Except

end

section

namespace Seven.EndLoss
open WholeGate Dense ClassTree Prefix Cuts Reflection MovePrice LowLoss.Near
def Bonus (p : K → Nat) (a : List V) (U _M : Int) :=
  ∀ j, simple cls j → 2 ≤ j.length → light j 2 → 3 ≤ cycleCost j → cycleCost j ≤ 60 →
    26 ≤ cycleCost j + 4*Micro.loss j → atMostOne cls a j →
    Payment.newValue p j ≤ U*(cycleCost j-1)

theorem tested (c : Code) (key : c.fixed a) (paid : c.payable=true) (ok : screen c 0=true) :
    Bonus (Dense.price c.p) a c.unit c.cap := by
  intro j sp sz low lo hi pf one
  unfold Payment.newValue
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨m,_,yes⟩ := checkUpTo_core c (zeroHits c paid key) ok sp sz low one lo hi (by omega)
  have := of_decide_eq_true yes
  unfold Micro.loss at pf
  omega

private theorem viaRename (P : Rename.Perm) (a b : V) (xs : List V) :
    via heavyEdge (Rename.state P a) (xs.map (Rename.state P)) (Rename.state P b) =
      via heavyEdge a xs b := by
  induction xs generalizing a <;> simp_all [via,heavyEdge]

theorem Bonus.rename (P : Rename.Perm) (h : Bonus p (a.map (Rename.state P)) U M) :
    Bonus (Rename.pull P p) a U M := by
  intro j sp sz low lo hi pf one
  have k : light (j.map (Rename.state P)) 2 := by
    rw [light_iff] at low ⊢
    cases j <;> simp_all [tour,viaRename]
  have less := h _ ((Rename.simple_map P _).mpr sp) (by simpa using sz) k (by simpa using lo)
    (by simpa using hi) (by simpa [Micro.loss] using pf) (Rename.one_map P one)
  simpa [Rename.newValue_map] using less

theorem Bonus.reflect (h : Bonus p (flip a) U M) : Bonus (reflected p) a U M := by
  intro j sp sz low lo hi pf one
  have k : light (flip j) 2 := by
    rw [light_iff] at low ⊢
    have e : symmetric heavyEdge := by intro x y; simp [heavyEdge,Reflection.rev_delta]
    rw [tour_flip _ e];exact low
  have less := h (flip j) (Reflection.rev_simple _ sp) (by simpa using sz) k (by simpa using lo)
    (by simpa using hi) (by simpa [Micro.loss] using pf) (one_flip one)
  simpa [newValue_flip] using less
end Seven.EndLoss

end

section

namespace Seven.EndLoss
open ClassTree Prefix Dense Cuts.Early.Interval BridgePrice

def enough (k : Nat) (l m r : List Row) :=
  ∃ p U M, Prices p (states l ++ states r) U M ∧ Bonus p (states l ++ states r) U M ∧
    surplus p U m < target p U M k (l.length + r.length)

def shortEnds := ∀ k z l f b r m, Case k z l f b r → 28 ≤ Ends.D z → r.length ≤ 20 →
  Ends.Bridge z l f b r m → enough k l m r

private theorem renameCheap (P : Rename.Perm)
    (h : enough k (permute P l) (permute P m) (permute P r)) : enough k l m r := by
  obtain ⟨p,U,M,ok,cap,s⟩ := h
  rw [Rename.states_map,Rename.states_map,←List.map_append] at ok cap
  refine ⟨Rename.pull P p,U,M,ok.rename P,Bonus.rename P cap,?_⟩
  simpa [surplus,target,permute,Rename.full_map,Rename.value_map] using s

private theorem flipCheap (vl : Dense.Sizes l) (vm : Dense.Sizes m) (vr : Dense.Sizes r)
    (h : enough k (Dense.back r) (Dense.back m) (Dense.back l)) : enough k l m r := by
  obtain ⟨p,U,M,ok,cap,s⟩ := h
  rw [Dense.states_back vl,Dense.states_back vr] at ok cap
  have fixed : MovePrice.Test p (Reflection.flip (states l ++ states r)) U M 0 := by
    unfold Reflection.flip
    rw [List.reverse_append,List.map_append]
    exact ok.test
  have extra : Bonus p (Reflection.flip (states l ++ states r)) U M := by
    unfold Reflection.flip
    rw [List.reverse_append,List.map_append]
    exact cap
  refine ⟨MovePrice.reflected p,U,M,⟨ok.scale,ok.limit,MovePrice.transport_flip fixed⟩,
    Bonus.reflect extra,?_⟩
  rw [surplus,MovePrice.value_flip,target,MovePrice.full_flip]
  rw [surplus,Dense.states_back vm,Dense.back_length,Dense.back_length,Dense.back_length,
      Nat.add_comm r.length] at s
  exact s
private theorem passCheap (c : WholeGate.Code) (dir : Bool)
    (con : Pairs.Connect a m b) (hp : Profile k a m b)
    (e : Pairs.raw a = Pairs.left z.a) (f : Pairs.raw b = Pairs.right z.b z.k)
    (ok : c.payable = true) (cap : screen c 0 = true) (yes : gate z c dir = true) :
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
  refine ⟨price c.p,c.unit,c.cap,prices,tested c fixed ok cap,?_⟩
  rw [←c.full] at yes
  exact sound c.p dir con hp prices (by omega) yes

def BoundedPairs := ∀ i ∈ Pairs.approved, ∃ (c : WholeGate.Code) (dir : Bool),
    c.payable = true ∧ c.score=i ∧ highP c=true ∧ gate (Pairs.decode i) c dir = true

theorem placedCheap (all : BoundedPairs) (h : Pairs.PricedPlacement a m b π z)
    (hp : Profile k a m b) (endA : 28 ≤ Ends.D a) (endB : 28 ≤ Ends.D b) : enough k a m b := by
  obtain ⟨c,d,ok,key,pass,g⟩ := all _ h.passed
  rw [Pairs.decode_eligible h.inScope] at g
  unfold highP at pass
  rw [key,Pairs.decode_eligible h.inScope] at pass
  have cap : screen c 0=true := by
    rcases Bool.or_eq_true_iff.mp pass with nope|yes
    · have clash := of_decide_eq_true nope
      rw [←h.head,←h.tail,Pairs.raw_drift,Pairs.raw_drift] at clash
      simp only [Pairs.drift_map] at clash
      omega
    · exact yes
  exact renameCheap π (passCheap c d h.connected (hp.renamed π) h.head h.tail ok cap g)

theorem verifyBridges (tip : Pairs.tipCheck = true) (pre : Pairs.testAll Pairs.active = true)
    (all : BoundedPairs) : shortEnds := by
  intro k z l f b r m h high _ sep
  have hi : 22 ≤ Ends.D z := by have := h.mode; omega
  have hp := profileCase h sep
  rw [(sep.parts h.cuts h.valid).1,Ends.D_append,Ends.D_append] at high
  have t := sep.upper
  have x : 28 ≤ Ends.D l := by omega
  have y : 28 ≤ Ends.D r := by omega
  rcases Pairs.reduce tip pre h.cuts sep h.valid hi with ⟨π,q,p⟩ | ⟨π,q,p⟩
  · exact placedCheap all p hp x y
  · obtain ⟨a,v,c⟩ := (Pairs.Connect.fromBridge h.cuts sep h.valid hi).parts
    exact flipCheap a.sizes v.sizes c.sizes (placedCheap all p hp.mirrored
      (by simpa [Ends.D_back] using y) (by simpa [Ends.D_back] using x))

private theorem bounded (cs : List WholeGate.Code)
    (all : cs.all WholeGate.Code.payable = true)
    (pass : cs.all (fun c => BridgePrice.gate (Pairs.decode c.score) c c.mixed) = true)
    (eq : cs.map WholeGate.Code.score = Pairs.approved)
    (caps : cs.all highP = true) : shortEnds := by
  apply verifyBridges Pairs.tipSuccess Pairs.successful
  intro i h
  rw [←eq, List.mem_map] at h
  obtain ⟨c,mc,rfl⟩ := h
  exact ⟨c,c.mixed,List.all_eq_true.mp all c mc,rfl,List.all_eq_true.mp caps c mc,
    List.all_eq_true.mp pass c mc⟩

theorem shortPass : shortEnds :=
  bounded Tables.tableP (Tables.paid _ Tables.paidP) Tables.joinsP Tables.labelsP EndLoss.paidP
end Seven.EndLoss

end

section

namespace Seven.Cost137.SmallPair
open ClassTree Cuts Cuts.Early Cuts.Early.LossTest
set_option maxHeartbeats 1600000

theorem range (h : Reflection.Eligible q rs b) (ex : Exceptional q w ks s ell)
    (cost : cycleCost w=3) (re : ks.Perm [u,v])
    (long : 29 ≤ openCost u) (pos : 0 < score u) :
    7 ≤ score u ∧ openCost u ≤ 131 ∧
    (score u ≤ 9 → 110-score u ≤ openCost u ∧ s ≤ score u-5) ∧
    (score u=7 → (openCost u=104 ∨ openCost u=108 ∨ openCost u=112 ∨ openCost u=116) ∧
      (score v=3 ∧ s=1 ∨ score v=4 ∧ s=2)) ∧
    (s ≤ score u-4 ∨ 20 ≤ score u) := by
  have n : ks.length=2 := re.length_eq
  have a := ex.2.1
  have low := (ex.2.2.2.2.2.2.2.1 cost u v re long pos).2.2.2
  have high := three h ex cost re long pos
  obtain ⟨six,one⟩ := SoloLoss.threeBound h a cost
  have sum := a.scores
  have sz := a.charges
  rw [show total score ks=total score [u,v] from Payment.permSum score re] at sum
  rw [show total charge ks=total charge [u,v] from Payment.permSum charge re] at sz
  simp [total,charge] at sz sum
  have vm := re.mem_iff.mpr (show v∈[u,v] by simp)
  have non := a.restLoss
  have g := a.cut.allGood v vm
  obtain ⟨nr,eq,nn,_,_,_⟩ := cheapBounds _ g.1 g.2.1 g.2.2
  have ne : v.length ≠ 0 := fun z=>g.1 (List.length_eq_zero_iff.mp z)
  by_cases huge : 29 ≤ openCost v
  · have := low huge
    omega
  have cap := ex.2.2.2.2.2.2.2.2.1.1 v vm (by omega)
  simp [Few.RichCard.peak,n] at cap
  have mx : score u=7 → 16≤openCost v := by
    intro y
    rcases Six.classify g (by omega) (by omega) with ti | med
    · unfold tiny at ti
      omega
    · exact Int.le_trans (by decide) med.1
  have ar : score u = 4*earning u-(openCost u+1) := rfl
  omega

theorem soloRange (h : Reflection.Eligible q rs b) (ex : Exceptional q w ks s ell)
    (cost : cycleCost w=3) (eq : ks=[u]) :
    95 ≤ openCost u ∧ openCost u ≤ 133 ∧ score u+21=164-openCost u+4*ell ∧
      10 ≤ score u ∧ Shoulder u 34 := by
  have a := ex.2.1
  obtain ⟨six,one⟩ := SoloLoss.threeBound h a cost
  have sum := a.scores
  have sz := a.charges
  have gain := a.gains
  have non := a.restLoss
  have lim := (Losses137.single u (a.cut.allGood u (by simp [eq]))).1
  simp [eq,total,charge] at sum sz gain lim
  have sh := ex.2.2.2.2.2.2.1.2.2 u eq
  exact ⟨by omega,by omega,by omega,by omega,sh⟩
end Seven.Cost137.SmallPair

end

section

namespace Seven.Cost137.SmallPair
open ClassTree Cuts Cuts.Early.LossTest Prefix Dense Cuts.Early.Interval

theorem arm (h : Reflection.Eligible q rows b0) (ex : Exceptional q w ks s ell)
    (cost : cycleCost w=3) (pm : ks.Perm [u,y]) (lo : 29≤openCost u) (pos : 0<Cuts.score u)
    (v : Valid rs) (eq : states rs = u) (dir : z=rs ∨ z=back rs)
    (valid : Valid z) (cuts : Ends.Extrema z l f b t)
    (de : Ends.D z = Cuts.score u + 21) (peak : 29 ≤ Ends.D l) :
    34 ≤ l.length := by
  have a := ex.2.1
  have high := cuts.peaks.1
  have rg := (range h ex cost pm lo pos).2.2.2.2
  have vl := (cuts.left ▸ valid).parts.1
  by_cases expensive : 20 ≤ Cuts.score u
  · have m := Losses137.allRows 8 43 43 (by decide) Losses137.fortyThree l vl
    unfold Ends.D at high de
    omega
  have nz : rs ≠ [] := by
    have := (a.cut.allGood u (pm.mem_iff.mpr (.head _))).1
    intro e
    simp [e,states] at eq
    exact this eq
  have left : 23 ≤ l.length := by
    apply Classical.byContradiction; intro bad
    have bound := LongScan.height_bound vl (n:=22) (by omega)
    change Ends.D l ≤ 28 at bound
    omega
  apply Classical.byContradiction; intro bad
  have ub : s ≤ Ends.D (back l)-29+4*([y].length:Int) := by rw [Ends.D_back];simp;omega
  have pay := SoloMulti.reserve a pm ub v eq nz
  have take : SoloMulti.Reserve (Ends.D (back l)-29) z := by
    rcases dir with e|e <;> rw [e]
    · exact pay
    · exact pay.mirror v.sizes
  have past := cuts.mirror valid
  have dist := back_length l
  exact SoloMulti.reject (SoloMulti.through33 _ (by omega) (by omega)) valid.mirror past.right (take.mirror valid.sizes)
    past.last past.before (by rw [Ends.D_back];omega) (by omega)

theorem pairShoulder (h : Reflection.Eligible q rows b0) (ex : Exceptional q w ks s ell)
    (cost : cycleCost w=3) (pm : ks.Perm [u,y]) (lo : 29≤openCost u)
    (high : 8 ≤ Cuts.score u) : Shoulder u 34 := by
  obtain ⟨rs,eq,v,len⟩ := packGood (ex.2.1.cut.allGood u (pm.mem_iff.mpr (.head _)))
  obtain ⟨z,l,f,b,t,dir,valid,d,_,cuts,longer⟩ := Ends.orient rs v
  have de : Ends.D rs = Cuts.score u + 21 := by
    unfold Ends.D Cuts.score earning charge
    rw [eq,len];omega
  have ht := cuts.peaks.1
  exact ⟨rs,z,l,f,b,t,v,eq,dir,valid,cuts,by omega,
    arm h ex cost pm lo (by omega) v eq dir valid cuts (by omega) (by omega),longer⟩
end Seven.Cost137.SmallPair

end

section

namespace Seven.Cost137.SmallPair
open ClassTree Cuts Cuts.Early Cuts.Early.LossTest
set_option maxHeartbeats 1000000

theorem cases (h : Reflection.Eligible q rs b) (ex : Exceptional q w ks s ell)
    (n : ks.length=2) :
    ∃ u∈ks, 29≤openCost u ∧
      ((3≤cycleCost w ∧ 7≤score u) ∨
       (14≤cycleCost w ∧ 26≤cycleCost w+4*Micro.loss w ∧
         cycleCost w+4*Micro.loss w≤30 ∧ 4≤score u)) := by
  have a := ex.2.1
  have sig := ex.2.2.1
  unfold Stamp at sig
  dsimp only at sig
  by_cases high : ∃ u∈ks, 29≤openCost u ∧ 7≤score u
  · obtain ⟨u,m,c,d⟩ := high
    exact ⟨u,m,c,.inl ⟨by omega,d⟩⟩
  have low (v : List V) (vm : v∈ks) :
      score v ≤ 6 ∧ (5 ≤ score v → 29≤openCost v) := by
    by_cases sh : openCost v≤28
    · by_cases score5 : 5≤score v
      · obtain ⟨u,m,c,d⟩ := ex.2.2.2.2.2.2.2.2.1.2.1 ⟨v,vm,sh,score5⟩
        exact (high ⟨u,m,c,by omega⟩).elim
      · omega
    · by_cases score7 : 7≤score v
      · exact (high ⟨v,vm,by omega,score7⟩).elim
      · omega
  obtain ⟨u,um,lo,pos⟩ := ex.2.2.2.2.2.1
  obtain ⟨x,y,eq⟩ := List.append_of_mem um
  have pm : ks.Perm (u::(x++y)) := by rw [eq];exact List.perm_middle
  generalize x++y=rest at pm
  have len := pm.length_eq
  match rest with
  | [v] =>
    have vm := pm.mem_iff.mpr (show v∈[u,v] by simp)
    have tu := low u um
    have tv := low v vm
    by_cases cost : cycleCost w=3
    · exact (high ⟨u,um,lo,three h ex cost pm lo pos⟩).elim
    have sum := a.scores
    rw [show total score ks=total score [u,v] from Payment.permSum score pm] at sum
    simp [total] at sum
    have z := a.restLoss
    have c := a.restCost
    by_cases four : 4≤score u
    · exact ⟨u,um,lo,.inr (by omega)⟩
    · exact ⟨v,vm,by omega,.inr (by omega)⟩
  | [] | _::_::_ => simp at len;omega
end Seven.Cost137.SmallPair

end

section

namespace Seven.Except
open Cuts Cuts.Early.Interval Cuts.Early.Whole Cuts.Early.LossTest ClassTree
set_option maxHeartbeats 1000000

theorem demand (ct : Account q w ks s ell)
    (mem : u ∈ ks)
    (sub : within a u) (ok : Prices p a U M) :
    target p U M ks.length 0 ≤ Payment.value p u - U*openCost u + owing p U w := by
  obtain ⟨l,r,e⟩ := List.append_of_mem mem
  have re : ks.Perm ([u]++(l++r)) := by rw [e];exact List.perm_middle
  obtain ⟨other,perm,one⟩ := Losses137.selectKernel q ct.cut re
  have each : ∀ x ∈ other++q.ws, atMostOne cls a x := by
    intro x m i j hi si hj sj
    have only := one x m
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at only
    exact only i j (sub _ hi) si (sub _ hj) sj
  unfold owing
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
    unfold target at strict
    rw [show (ks.length:Int)=(other.length:Int)+1 by omega] at strict ⊢
    rw [Int.add_sub_cancel,Int.mul_sub (other.length:Int),Int.mul_comm (other.length:Int) U] at strict
    simp only [Int.mul_sub,Int.mul_add,Int.mul_zero,Int.mul_one] at *
    omega

open Prefix Dense Reflection
def Required (k : Nat) (cw : List V) (z : List Row) :=
  ∀ p a U M, within a (states z) → Prices p a U M →
    target p U M k 0 ≤ Cuts.Early.Interval.surplus p U z + owing p U cw

theorem required (ct : Account q cw ks s ell) (scope : Scope cw u)
    (mem : u ∈ ks) (v : Dense.Valid w) (repr : states w = u)
    (cost : openCost u = w.length) (dir : z=w ∨ z=Dense.back w) :
    ∃ x, Scope x (states z) ∧ cycleCost x=cycleCost cw ∧ Micro.loss x=Micro.loss cw ∧
      Required ks.length x z := by
  rcases dir with E|E
  · refine ⟨cw,by rwa [E,repr],rfl,rfl,?_⟩
    intro p a U M sub ok
    rw [E,repr] at sub
    simpa [E,Cuts.Early.Interval.surplus,repr,cost] using demand ct mem sub ok
  · refine ⟨flip cw,?_,by simp,by simp [Micro.loss],?_⟩
    · rw [E,Dense.states_back v.sizes,repr]
      exact scope.rev
    intro p a U M sub ok
    rw [E,Dense.states_back v.sizes,repr] at sub
    change within a (flip u) at sub
    have backSub : within (flip a) u := by
      intro i hi
      have t := sub _ ((hit_flip _ _).mp hi)
      simpa [hit_flip] using t
    have backTest : Prices (MovePrice.reflected p) (flip a) U M := by
      refine ⟨ok.scale,ok.limit,MovePrice.transport_flip ?_⟩
      exact ok.test.replace (by simp [hit_flip])
    have paid := demand ct mem backSub backTest
    have cp : owing (MovePrice.reflected p) U cw = owing p U (flip cw) := by
      simp [owing,MovePrice.newValue_flip]
    rw [cp] at paid
    rw [target,MovePrice.full_flip,MovePrice.value_flip,cost] at paid
    rw [E,Cuts.Early.Interval.surplus,Dense.states_back v.sizes,repr,Dense.back_length]
    exact paid
end Seven.Except

end

section

namespace Seven.Except
open ClassTree Prefix Dense Cuts.Early.Interval Cuts.Early.LossTest
open Cost137 Reflection Cuts.Early.Whole
set_option maxHeartbeats 1250000

def Pitch := ∃ k w z l f b t, Case 2 z l f b t ∧ Scope w (states z) ∧
  Band k w z t ∧ Required k w z

theorem coveredPath (h : Eligible q rs b) (x : Exceptional q w ks s ell) : Scope w q.p := by
  have a := x.2.1
  have key := x.2.2.1
  obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree w a.mem
  have light := (Micro.noHeavy q (Int.le_of_eq h.2.2.1) h.2.2.2.1).2 w a.mem
  have one := (Payment.rerootBound (fun _=>0) q.p q.ws q.tree q.p q.ws (.refl _)).2 w a.mem
  refine ⟨sp,sz,light,one,?_⟩
  by_cases c3 : cycleCost w=3
  · exact .inr (LowHigh.threeScope h a.mem c3)
  left
  have := a.loss
  have := a.restLoss
  have := a.restCost
  have := (Losses137.profile a).1
  unfold Stamp at key
  dsimp only at key
  unfold ordinary
  omega

theorem single (h : Eligible q rs b) (ex : Exceptional q w [u] s ell) : Pitch := by
  have a := ex.2.1
  have pf := coveredPath h ex
  have limits := pf.limits
  obtain ⟨v,z,l,f,b,t,vv,_,sz⟩ := SoloLoss.long34 h.2.2.1 h.2.2.2.1 a (by omega)
  have path : u=q.p := by simpa using a.cut.flatten
  have eq : states v=u := by rw [vv.path,path]
  have n : z.length=v.length := by rcases vv.dir with e|e <;> simp [e]
  have charge := a.charges
  simp [Cuts.total,Cuts.charge] at charge
  have count := vv.cnt
  have d := vv.value
  have lo := a.restCost
  have loss := a.restLoss
  have cost : openCost u = v.length := by omega
  obtain ⟨w',info,c,k,need⟩ := required a (path.symm ▸ pf) (List.mem_cons_self ..) vv.valid eq cost vv.dir
  refine ⟨1,w',z,l,f,b,t,vv.interval,info,?_,need⟩
  unfold Band
  rw [c,k]
  left
  have key := ex.2.2.1
  unfold Stamp at key
  dsimp only at key
  refine ⟨rfl,sz,by omega,by omega,by omega,by omega,?_⟩
  intro three
  have := SmallPair.soloRange h ex three rfl
  omega

theorem two (h : Eligible q rs b) (ex : Exceptional q w ks s ell) (n : ks.length=2) : Pitch := by
  obtain ⟨u,mem,lo,high⟩ := SmallPair.cases h ex n
  have a := ex.2.1
  have path := coveredPath h ex
  have pf : Scope w u := path.sub (by
    intro i hit
    obtain ⟨t,m,e⟩ := List.mem_map.mp hit
    rw [←a.cut.flatten]
    exact List.mem_map.mpr ⟨t,List.mem_flatten.mpr ⟨u,mem,m⟩,e⟩)
  obtain ⟨L,R,eq⟩ := List.append_of_mem mem
  have perm : ks.Perm (u::(L++R)) := by rw [eq];exact List.perm_middle
  obtain ⟨y,pm⟩ : ∃ y, ks.Perm [u,y] := by
    generalize L++R=rest at perm
    have sz := perm.length_eq
    match rest with
    | [y] => exact ⟨y,perm⟩
    | [] | _::_::_ => simp at sz; omega
  have yMem := pm.mem_iff.mpr (show y∈[u,y] by simp)
  obtain ⟨_,_,_,len⟩ := packGood (a.cut.allGood y yMem)
  have cap := a.charges
  rw [show Cuts.total Cuts.charge ks=Cuts.total Cuts.charge [u,y] from Payment.permSum _ pm] at cap
  simp [Cuts.total,Cuts.charge] at cap
  have := a.cost
  have := a.restCost
  obtain ⟨v,z,l,f,b,t,vv,e,cost,d,data⟩ :=
    Ends.goodEnds u (a.cut.allGood u mem) (by omega) (by omega)
  have sz := data.sameLength
  have drift : Ends.D z = Cuts.score u + 21 := data.sameDrift.trans d
  obtain ⟨w',info,c,k,need⟩ := required a pf mem vv e cost data.direction
  rw [n] at need
  have cs : Case 2 z l f b t := ⟨data.valid,data.cuts,data.longer,by omega,by omega,.inr ⟨rfl,by omega⟩⟩
  refine ⟨2,w',z,l,f,b,t,cs,info,?_,need⟩
  unfold Band
  rw [c,k]
  right
  refine ⟨rfl,by omega,by omega,?_⟩
  intro three
  have pos : 0<Cuts.score u := by omega
  have bound := SmallPair.range h ex three pm lo pos
  refine ⟨by omega,by omega,by omega,?_⟩
  intro height
  have a := data.cuts.peaks.1
  have b := SmallPair.arm h ex three pm lo pos vv e data.direction data.valid data.cuts drift (by omega)
  have := data.longer
  omega

theorem pitch (h : Wide) : Pitch := by
  obtain ⟨q,rs,b,h,_,_,_,_,_,_,_,w,ks,s,l,ex⟩ := h
  have hi := ex.2.2.2.2.1
  obtain ⟨u,m,_⟩ := ex.2.2.2.2.2.1
  match ks with
  | [] => simp at m
  | [v] => exact single h ex
  | _::_::_ => exact two h ex (by simp at hi; simp;omega)
end Seven.Except

end

section

namespace Seven.Except
open ClassTree Prefix Dense LowFour.Swap WholeGate

private theorem leastFound (p : K → Nat) (xs : List K) (ne : xs ≠ []) :
    ∃ a ∈ xs, p a = Payment.least p xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x,.head _,rfl⟩
    | cons y ys =>
      obtain ⟨a,ha,eq⟩ := ih (by simp)
      by_cases small : p x ≤ p a
      · exact ⟨x,.head _,by simp [Payment.least,← eq,small]⟩
      · exact ⟨a,.tail _ ha,by simp [Payment.least,← eq,Nat.le_of_not_ge small]⟩

theorem swapChecked {c : Code} {debt : Nat}
    (fixed : c.fixed a) (paid : c.payable=true) (sw : swap w a) (one : atMostOne cls a w)
    (ok : swapTest c debt=true) : owing (price c.p) c.unit w ≤ debt := by
  obtain ⟨cost,v,y,mate,perm,no⟩ := sw
  have mem : item (Index.vId v) ∈ pairs := List.mem_map.mpr ⟨_,List.mem_range.mpr (Index.vId_lt v),rfl⟩
  have test := List.all_eq_true.mp ok _ mem
  simp only [swapMoney,item,LowFour.Swap.agrees mate,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at test
  let idsV := ids (Index.vId v) 5
  let idsY := ids (Index.vId y) 5
  have numeric : (idsV++idsY).Perm ((w.map cls).map Index.cId) := by
    rw [show idsV = _ from actual v 5 (by omega),show idsY = _ from actual y 5 (by omega),
      ←List.map_append,List.map_map]
    exact perm.map _
  have value : (pay c idsV:Int) + pay c idsY = Payment.value (price c.p) w := by
    rw [show idsV = _ from actual v 5 (by omega),show idsY = _ from actual y 5 (by omega),
      pays,pays,←Payment.valueAppend]
    exact Payment.permSum _ (perm.map cls)
  unfold owing Payment.newValue
  rw [cost,←value]
  rcases test with ((small|⟨first,second⟩)|money)|zero
  · change pay c idsV + pay c idsY ≤ _ at small
    omega
  · exact (no ⟨contacted c fixed paid first,contacted c fixed paid second⟩).elim
  · have ne : w.map cls ≠ [] := by
      intro e
      have h := perm.length_eq
      simp [visits] at h
      have g := congrArg List.length e
      simp only [List.length_map,List.length_nil] at g
      omega
    obtain ⟨i,hit,eq⟩ := leastFound (price c.p) _ ne
    have h := of_decide_eq_true (List.all_eq_true.mp money _
      (numeric.mem_iff.mpr (List.mem_map.mpr ⟨_,hit,rfl⟩)))
    change pay c idsV + pay c idsY ≤ 2*c.unit + debt + price c.p i at h
    omega
  · obtain ⟨i,hi,t⟩ := List.any_eq_true.mp zero
    obtain ⟨zi,z⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨j,hj,t⟩ := List.any_eq_true.mp z
    obtain ⟨diff,zj⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (numeric.mem_iff.mp hi)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (numeric.mem_iff.mp hj)
    have on := LowLoss.Band.zeroHits c paid fixed
    have e := one x y (on x (beq_iff_eq.mp zi)) hx (on y (beq_iff_eq.mp zj)) hy
    simp [e] at diff
end Seven.Except

end

section

namespace Seven.Except
open ClassTree Prefix Dense Cuts.Early.Interval WholeGate
set_option maxHeartbeats 850000

def Cheap := ∀ c ∈ Tables.allPaths, ∀ r, Lead.records[c.pieces]?=some r → LowPass c r

theorem repairLow (ready : Lead.Ready rec b a e) (v : Case 2 z l f b (a++e))
    (sz : 21 ≤ (a++e).length) (pf : Scope w (states a))
    (range : Band 1 w z (a++e)) (small : Ends.D z + z.length < 160)
    (checked : backupLow rec card h=true) : hand 1 w b a e := by
  have bounds := pf.limits
  unfold Band band at range
  have normal : ordinary (cycleCost w) (Micro.loss w) := by
    rcases pf.profile with ordinary|⟨cost,_⟩
    · exact ordinary
    · omega
  have loss : Micro.loss w < 5 := by omega
  simp only [backupLow,Bool.and_eq_true] at checked
  let c := revised rec card
  have mask : c.mask=rec.mask := rfl
  have len : c.rows=rec.size := rfl
  have fixed := LongScan.fix_of_ready c ready mask
  have paid := Sprint.sound c checked.1.1
  have prices := getPrice c fixed paid rfl
  have mg := NearTri.standardMargins c ready mask (v.cuts.right ▸ v.valid) prices
  have free : owing (price c.p) c.unit w ≤ 0 := by
    rcases screened c h fixed paid checked.1.2 pf.sp pf.size pf.light normal pf.one with free|⟨_,_,high⟩
    · unfold owing;omega
    have := of_decide_eq_true high
    unfold Micro.loss at loss
    omega
  have good : LongScan.adequate Low.profile z (a++e) := by
    unfold LongScan.adequate Low.profile
    dsimp only
    omega
  have hit := LongScan.bound_OK c ready v sz len mg good checked.2
  simp only [Low.profile,Int.sub_zero] at hit
  refine ⟨_,_,_,prices,?_⟩
  rw [←LongScan.cashF,←LongScan.cashF,target,c.full,ready.rows,←len]
  change LongScan.cash c false b + LongScan.cash c false e + owing (price c.p) c.unit w <
    LongScan.target c 1
  omega

theorem baseline (low : Cheap) (c : Code) (mem : c ∈ Tables.allPaths) (ready : Lead.Ready rec b a e)
    (range : Band k w z (a++e)) (v : Case 2 z l f b (a++e)) (scope : Scope w (states a))
    (sz : 21 ≤ (a++e).length) (here : Lead.records[c.pieces]?=some rec)
    (mask : c.mask=rec.mask) (len : c.rows=rec.size)
    (prices : Prices (price c.p) (states a) c.unit c.cap) (valid : LongScan.valid c rec=true)
    (free : owing (price c.p) c.unit w ≤ 0) : hand k w b a e := by
  have mg := NearTri.standardMargins c ready mask (v.cuts.right ▸ v.valid) prices
  have limits := scope.limits
  have alt : (k=1 → Ends.D z+z.length < 160 → Low.test c rec=true) ∨ hand k w b a e := by
    by_cases special : k=1 ∧ Ends.D z+z.length < 160
    · obtain ⟨rfl,small⟩ := special
      rcases low c mem _ here with ok|⟨card,h,ok⟩
      · exact .inl (fun _ _ => ok)
      · exact .inr (repairLow ready v sz scope range small ok)
    · left;intro e t;exact (special ⟨e,t⟩).elim
  rcases alt with ok|done
  case inr => exact done
  have pass : LongScan.cash c false b + LongScan.cash c false e < LongScan.target c k := by
    rcases range with ⟨rfl,hi,g,d,n,caseLow,_⟩|⟨rfl,_⟩
    · by_cases normal : 160 ≤ Ends.D z + z.length
      · have case1 : Case 1 z l f b (a++e) :=
          ⟨v.valid,v.cuts,v.longer,v.lo,v.hi,.inl ⟨rfl,by omega,by unfold Ends.D at normal;omega⟩⟩
        exact LongScan.validAny c ready case1 sz len mg valid
      · obtain ⟨cost,top⟩ := caseLow (by omega)
        have good : LongScan.adequate Low.profile z (a++e) := by
          unfold LongScan.adequate Low.profile
          dsimp only
          omega
        have hit := LongScan.bound_OK c ready v sz len mg good (ok rfl (by omega))
        simpa only [Low.profile,Int.sub_zero] using hit
    · exact LongScan.validAny c ready v sz len mg valid
  refine ⟨_,_,_,prices,?_⟩
  rw [←LongScan.cashF,←LongScan.cashF,target,c.full,ready.rows,←len]
  change LongScan.cash c false b + LongScan.cash c false e + owing (price c.p) c.unit w <
    LongScan.target c k
  omega

theorem special (ready : Lead.Ready rec b a e)
    (range : Band k w z (a++e)) (v : Case 2 z l f b (a++e))
    (sz : 21 ≤ (a++e).length) (sw : swap w (states a)) (one : atMostOne cls (states a) w)
    (x : Third) (find : Lead.records[x.index]?=some rec) (check : x.correct=true) : hand k w b a e := by
  simp only [Third.correct,find,Bool.and_eq_true] at check
  let c := revised rec x.card
  have mask : c.mask=rec.mask := rfl
  have len : c.rows=rec.size := rfl
  have fixed := LongScan.fix_of_ready c ready mask
  have paid := Sprint.sound c check.1.1
  have prices := getPrice c fixed paid rfl
  have mg := NearTri.standardMargins c ready mask (v.cuts.right ▸ v.valid) prices
  have card := swapChecked fixed paid sw one check.1.2
  have ⟨three,y,u,_,pm,_⟩ := sw
  have size := pm.length_eq
  simp [visits] at size
  have loss : Micro.loss w = 6 := by unfold Micro.loss;omega
  have floor : LongScan.swapScope k (Ends.D z) z.length (a++e).length := by
    unfold LongScan.swapScope
    unfold Band band at range
    omega
  have pass := LongScan.swap_OK c ready v sz len mg floor check.2
  refine ⟨_,_,_,prices,?_⟩
  rw [←LongScan.cashF,←LongScan.cashF,target,c.full,ready.rows,←len]
  change LongScan.cash c false b + LongScan.cash c false e + owing (price c.p) c.unit w <
    LongScan.target c k
  omega
end Seven.Except

end

section

namespace Seven.Except
open ClassTree Dense WholeGate Prefix Cuts.Early.Interval
set_option maxHeartbeats 1200000

theorem localArm (usual : Normal) (low : Cheap) (twins : PairsOK)
    (pf : Scope w (states z)) (range : Band k w z t) (h : Case 2 z l f b t) (sz : 21 ≤ t.length)
    (first : ∀ r rs, t=r::rs → Index.vId r.1 = 0) :
    ∃ a e, t=a++e ∧ hand k w b a e := by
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
  have inside : Scope w (states a) := pf.sub (by
    rw [h.cuts.right]
    simp only [Cuts.Early.Whole.within,hits,states,List.flatMap_append,List.map_append,List.mem_append]
    exact fun _ hi => .inr (.inl hi))
  have mark : Lead.records[c.pieces]?=some rec := by rwa [idx]
  have inexpensive (cheap : owing (price c.p) c.unit w ≤ 0) :=
    baseline low c mc ready range h inside sz mark yes.1.2.2 yes.1.2.1 prices yes.2 cheap
  refine ⟨a,e,rfl,?_⟩
  rcases inside.profile with normal|pair
  · obtain ⟨h',ts,ok,cover⟩ := usual c mc
    rcases screened c h' fixed pay ok pf.sp pf.size pf.light normal inside.one with cheap|⟨m,fit,expensive⟩
    · exact inexpensive (by unfold owing;omega)
    obtain ⟨ticket,tMem,good⟩ := List.any_eq_true.mp expensive
    obtain ⟨id,cost,size,known⟩ := matchScope ticket good fit
    obtain ⟨d,win⟩ := cover ticket tMem rec (by rwa [id])
    exact restored ticket d ready known cost size pf h range sz win
  rcases twins c mc with cheap|⟨x,i,ok⟩
  · exact inexpensive (swapChecked fixed pay pair inside.one cheap)
  · exact special ready range h sz pair inside.one x (by rwa [i]) ok

private theorem undo (P : Rename.Perm) (e : permute P w = a++b) :
    w = permute P.symm a ++ permute P.symm b := by
  have := congrArg (List.map (Rename.row P.symm)) e
  simpa only [permute,Rename.rows_left,List.map_append] using this

theorem arms (usual : Normal) (low : Cheap) (twins : PairsOK)
    (pf : Scope w (states z)) (range : Band k w z t) (c : Case 2 z l f b t) (len : 21 ≤ t.length) :
    ∃ a e, t=a++e ∧ hand k w b a e := by
  cases t with
  | nil => simp at len
  | cons x xs =>
    let P := Rename.normalize x.1
    have start : ∀ y ys, permute P (x::xs) = y::ys → Index.vId y.1 = 0 := by
      intro y ys e
      have eq := (List.cons.inj e).1
      rw [←eq]
      exact Index.vId_zero _ (Rename.normalized x.1)
    have only : Scope (w.map (Rename.state P)) (states (permute P z)) := by
      rw [Rename.states_map]; exact pf.move P
    have area : Band k (w.map (Rename.state P)) (permute P z) (permute P (x::xs)) := by
      unfold Band
      rw [driftRename]
      simpa [Band,Micro.loss,permute] using range
    obtain ⟨a,e,split,ok⟩ := localArm usual low twins only area (c.rename P) (by simpa [permute] using len) start
    refine ⟨permute P.symm a,permute P.symm e,undo P split,hand.rename P ?_⟩
    simpa [permute,List.map_map,Function.comp_def] using ok
end Seven.Except

end

section

namespace Seven.Except
open ClassTree Dense Prefix Cuts.Early.Interval Cuts.Early.Whole

private theorem target_add (p : K → Nat) (U M : Int) (k R : Nat) :
    target p U M k R = target p U M k 0 + U*(R:Int) := by
  simp only [target,Int.mul_sub,Int.natCast_zero,Int.mul_zero];omega

theorem noArms (need : Required k w (b++a++e)) : ¬ hand k w b a e := by
  rintro ⟨p,U,M,ok,strict⟩
  have sub : within (states a) (states (b++a++e)) := by
    simp only [within,hits,states,List.flatMap_append,List.map_append,List.mem_append]
    exact fun _ hi => .inl (.inr hi)
  have wanted := need _ _ _ _ sub ok
  rw [surplusAdd,surplusAdd] at wanted
  have fixed : surplus p U a = - (U*(a.length:Int)) := by
    rw [surplus,Payment.zeroValue p _ ok.test.1,Int.zero_sub]
  rw [fixed] at wanted
  rw [target_add] at strict
  omega

theorem noBridge (v : Case 2 z l f b r) (short : r.length≤20)
    (pf : Scope w (states z)) (ran : Band k w z r) (need : Required k w z) : False := by
  have limits := pf.limits
  rcases ran with ⟨_,sz,_⟩|⟨rfl,_,drift,_⟩
  · omega
  have high : 25 ≤ Ends.D z := by omega
  have := v.longer
  have j : ∃ m, Ends.Bridge z l f b r m := Ends.separate v.cuts v.valid (by omega) (by omega) short (by have := v.lo;omega)
  obtain ⟨m,j⟩ := j
  have sub : within (states l ++ states r) (states z) := by
    rw [(j.parts v.cuts v.valid).1]
    simp only [within,hits,states,List.flatMap_append,List.map_append,List.mem_append]
    exact fun _ hi => hi.imp_left Or.inl
  have scope := pf.sub sub
  obtain ⟨p,U,M,ok,low,strict⟩ : ∃ p U M, Prices p (states l++states r) U M ∧
      Payment.newValue p w ≤ U*(cycleCost w-1) ∧
      surplus p U m < target p U M 2 (l.length+r.length) := by
    rcases drift with high|⟨large,_,high⟩
    · obtain ⟨p,U,M,ok,plus,strict⟩ := EndLoss.shortPass _ _ _ _ _ _ _ v high short j
      exact ⟨_,_,_,ok,plus w scope.sp scope.size scope.light (by omega) (by omega) (by omega) scope.one,strict⟩
    · obtain ⟨p,U,M,ok,plus,strict⟩ := EndPlus.shortPass _ _ _ _ _ _ _ v high short j
      exact ⟨_,_,_,ok,plus w scope.sp scope.size scope.light large (by omega) (by omega) scope.one,strict⟩
  have wanted := need _ _ _ _ sub ok
  rw [(j.parts v.cuts v.valid).1,surplusAdd,surplusAdd] at wanted
  have fixed := Payment.zeroValue p _ ok.test.1
  rw [Payment.valueAppend] at fixed
  rw [target_add,Int.natCast_add,Int.mul_add] at strict
  unfold surplus owing at wanted
  unfold surplus at strict
  omega

theorem finish (plain : Normal) (cheap : Cheap) (pairs : PairsOK) : ¬ Cost137.Wide := by
  intro h
  obtain ⟨k,w,z,l,f,b,t,h,pf,range,need⟩ := pitch h
  by_cases many : 21 ≤ t.length
  · obtain ⟨a,e,split,pass⟩ := arms plain cheap pairs pf range h many
    rw [h.cuts.right,split,←List.append_assoc] at need
    exact noArms need pass
  · exact noBridge h (by omega) pf range need
end Seven.Except

end

section

namespace Seven.Except
theorem notWide : ¬ Cost137.Wide := finish normal (fun _ m _ e => Low.confirmed m e) pairsOK
theorem restricted (h : Reflection.Eligible q rs b) : Remaining.Four q := by
  apply Classical.byContradiction
  intro no
  exact notWide (Cost137.wideFrom h no)

end Seven.Except

end

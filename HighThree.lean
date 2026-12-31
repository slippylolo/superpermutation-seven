import HighPay
import NearNeed
import ShortPay
import HighCards
import PeakSwapSound
import NearMargins
import HighReserve
import ThreeResult
import ClaimFocus

section

namespace Seven.LowHigh
open Cuts Cuts.Early.Interval Cuts.Early.Whole Cuts.Early.LossTest ClassTree
set_option maxHeartbeats 1000000

theorem demand (ct : Account q w ks s ell) (large : Scope q w)
    (mem : u ∈ ks) (count : 3 ≤ ks.length)
    (sub : within a u) (ok : Prices p a U M) (plus : Bonus p a U M) :
    target p U M 2 0 ≤ Payment.value p u - U*openCost u := by
  obtain ⟨l,r,e⟩ := List.append_of_mem mem
  have re : ks.Perm ([u]++(l++r)) := by rw [e];exact List.perm_middle
  obtain ⟨other,perm,one⟩ := Losses137.selectKernel q ct.cut re
  have each : ∀ x ∈ other++q.ws, atMostOne cls a x := by
    intro x m i j hi si hj sj
    have only := one x m
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at only
    exact only i j (sub _ hi) si (sub _ hj) sj
  obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree w ct.mem
  have kernel : within a q.p := by
    intro i m
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp (sub _ m)
    rw [←ct.cut.flatten]
    exact List.mem_map.mpr ⟨t,List.mem_flatten.mpr ⟨u,mem,ht⟩,eq⟩
  have cap : NearTri.credit p U M 0 w := by
    unfold NearTri.credit
    rw [Int.add_zero]
    exact plus.credit kernel ok (each w (List.mem_append_right _ ct.mem)) sp sz large
  simpa using NearTri.demand ct mem count sub ok cap

open Prefix Dense Reflection
def Required (k : Nat) (z : List Row) :=
  ∀ p a U M, within a (states z) → Prices p a U M → Bonus p a U M → target p U M k 0 ≤ Cuts.Early.Interval.surplus p U z

theorem required (ct : Account q cw ks s ell) (large : Scope q cw)
    (mem : u ∈ ks) (count : 3 ≤ ks.length) (v : Dense.Valid w) (repr : states w = u)
    (cost : openCost u = w.length) (dir : z=w ∨ z=Dense.back w) : Required 2 z := by
  intro p a U M sub ok plus
  rcases dir with E|E
  · rw [E,repr] at sub
    simpa [E,Cuts.Early.Interval.surplus,repr,cost] using demand ct large mem count sub ok plus
  · rw [E,Dense.states_back v.sizes,repr] at sub
    change within a (flip u) at sub
    have backSub : within (flip a) u := by
      intro i hi
      have t := sub _ ((hit_flip _ _).mp hi)
      simpa [hit_flip] using t
    have backTest : Prices (MovePrice.reflected p) (flip a) U M := by
      refine ⟨ok.scale,ok.limit,MovePrice.transport_flip ?_⟩
      exact ok.test.replace (by simp [hit_flip])
    have paid := demand ct large mem count backSub backTest (Bonus.backwards plus)
    rw [target,MovePrice.full_flip,MovePrice.value_flip,cost] at paid
    rw [E,Cuts.Early.Interval.surplus,Dense.states_back v.sizes,repr,Dense.back_length]
    exact paid
end Seven.LowHigh

end

section

namespace Seven.LowHigh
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
  bounded Tables.tableP (Tables.paid _ Tables.paidP) Tables.joinsP Tables.labelsP LowHigh.paidP
end Seven.LowHigh

end

section

namespace Seven.LowHigh
open WholeGate Prefix Cuts.Early.Interval
set_option maxHeartbeats 1000000

def Book := ∀ c ∈ Tables.allPaths, 0 < allowance c.pieces →
  ∀ rec, Lead.records[c.pieces]?=some rec →
    ∃ d : Code, d.payable=true ∧ screen d 0=true ∧ d.excess=0 ∧
      d.mask=rec.mask ∧ d.rows=rec.size ∧ LongScan.highValid d rec=true

theorem normal (book : Book) (h : Case 2 z l f b t) (high : 28 ≤ Ends.D z) (sz : 21 ≤ t.length)
    (first : ∀ r rs, t=r::rs → Index.vId r.1 = 0) :
    ∃ a e, t=a++e ∧ StrongArms 2 b a e := by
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
  have win (d : Code) (paid : d.payable=true) (small : screen d 0=true) (zero : d.excess=0)
      (mask : d.mask=rec.mask) (len : d.rows=rec.size)
      (pass : LongScan.valid d rec=true ∨ LongScan.highValid d rec=true) :
      StrongArms 2 b a e := by
    have key := LongScan.fix_of_ready d ready mask
    obtain ⟨lim,test⟩ := d.paid paid key
    rw [zero] at test
    have prices : Prices (Dense.price d.p) (states a) d.unit d.cap := ⟨by omega,by omega,test⟩
    have mg := NearTri.standardMargins d ready mask (h.cuts.right ▸ h.valid) prices
    refine ⟨_,_,_,prices,tested d key paid small,?_⟩
    rw [←LongScan.cashF,←LongScan.cashF,target,d.full,ready.rows,←len]
    rcases pass with ok|ok
    · exact LongScan.validAny d ready h sz len mg ok
    · exact LongScan.high_OK d ready h sz len mg high ok
  refine ⟨a,e,rfl,?_⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp paidPath c mc) with need|good
  · obtain ⟨d,paid,ok,zero,mask,len,valid⟩ := book c mc (of_decide_eq_true need) rec (by rwa [idx])
    exact win d paid ok zero mask len (.inr valid)
  · exact win c (List.all_eq_true.mp all c mc) good yes.1.1 yes.1.2.2 yes.1.2.1 (.inl yes.2)

theorem rename (P : Rename.Perm)
    (h : StrongArms k (permute P b) (permute P a) (permute P e)) : StrongArms k b a e := by
  obtain ⟨p,U,M,ok,plus,s⟩ := h
  rw [Rename.states_map] at ok plus
  refine ⟨Rename.pull P p,U,M,ok.rename P,Bonus.rename P plus,?_⟩
  simpa [surplus,target,permute,Rename.full_map,Rename.value_map] using s

private theorem undo (P : Rename.Perm) (e : permute P w = a++b) :
    w = permute P.symm a ++ permute P.symm b := by
  have := congrArg (List.map (Rename.row P.symm)) e
  simpa only [permute,Rename.rows_left,List.map_append] using this

theorem arms (book : Book) (high : 28 ≤ Ends.D z) (c : Case 2 z l f b t) (long : Ends.Long t) :
    ∃ a e, t=a++e ∧ StrongArms 2 b a e := by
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
    obtain ⟨a,e,split,ok⟩ := normal book (c.rename P) (by simpa [Pairs.drift_map] using high) (by simpa [permute] using len) start
    refine ⟨permute P.symm a,permute P.symm e,undo P split,rename P ?_⟩
    simpa [permute,List.map_map,Function.comp_def] using ok
end Seven.LowHigh

end

section

namespace Seven.LowHigh
open Prefix Cuts.Early.Interval Cuts.Early.LossTest Cuts.Early.Whole ClassTree
private theorem target_add (p : K → Nat) (U M : Int) (k R : Nat) :
    target p U M k R = target p U M k 0 + U*(R:Int) := by
  simp only [target,Int.mul_sub,Int.natCast_zero,Int.mul_zero]; omega

theorem noArms (need : Required k (b++a++e)) : ¬ StrongArms k b a e := by
  rintro ⟨p,U,M,ok,extra,strict⟩
  have sub : within (states a) (states (b++a++e)) := by
    simp only [within,hits,states,List.flatMap_append,List.map_append,List.mem_append]
    exact fun _ hi => .inl (.inr hi)
  have wanted := need _ _ _ _ sub ok extra
  rw [surplusAdd,surplusAdd] at wanted
  have fixed : surplus p U a = - (U*(a.length:Int)) := by
    rw [surplus,Payment.zeroValue p _ ok.test.1,Int.zero_sub]
  rw [fixed] at wanted
  rw [target_add] at strict
  omega

theorem noBridge (need : Required k (l++m++r)) : ¬ enough k l m r := by
  rintro ⟨p,U,M,ok,extra,strict⟩
  have sub : within (states l ++ states r) (states (l++m++r)) := by
    simp only [within,hits,states,List.flatMap_append,List.map_append,List.mem_append]
    exact fun _ hi => hi.imp_left Or.inl
  have wanted := need _ _ _ _ sub ok extra
  rw [surplusAdd,surplusAdd] at wanted
  have fixed := Payment.zeroValue p _ ok.test.1
  rw [Payment.valueAppend] at fixed
  rw [target_add,Int.natCast_add,Int.mul_add] at strict
  unfold surplus at wanted strict
  omega

theorem rejectCase (all : Book) (high : 28 ≤ Ends.D z) (c : Case 2 z l f b t)
    (cases : Ends.Long t ∨ (t.length ≤ 20 ∧ ∃ m, Ends.Bridge z l f b t m))
    (need : Required 2 z) : False := by
  rcases cases with long|⟨short,m,j⟩
  · obtain ⟨a,e,split,pass⟩ := arms all high c long
    rw [c.cuts.right,split,←List.append_assoc] at need
    exact noArms need pass
  · rw [(j.parts c.cuts c.valid).1] at need
    exact noBridge need (shortPass _ _ _ _ _ _ _ c high short j)

theorem rejectAt (all : Book) (a : Account q cyc ks s ell) (heavy : Scope q cyc)
    (count : 3 ≤ ks.length) (mem : u ∈ ks) (lo : 29 ≤ openCost u) :
    Cuts.score u < 7 := by
  by_cases pos : 7 ≤ Cuts.score u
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
  exact (rejectCase all (by omega) c d.cases (required a heavy mem count v repr cost d.direction)).elim

end Seven.LowHigh

end

section

namespace Seven.LowHigh
open ClassTree Prefix Reflection Cuts.Early.LossTest

theorem threeScope (h : Eligible q rs b) (mem : w ∈ q.ws) (three : cycleCost w=3) :
    Scope q w := by
  obtain ⟨v,y,mate,perm,closed,_⟩ := SoloLoss.threeDetailed h mem three
  have len : 7 ≤ w.length := by
    have n := perm.length_eq
    simp [visits] at n
    omega
  have pair := closed.kernelClaims h.1 h.2.1 mem (by omega) len
  have no := (List.pairwise_cons.mp pair).1 (y,5) (.head _)
  exact ⟨three,v,y,mate,perm,no⟩

theorem book : Book := by
  intro c m yes rec find
  have e := List.all_eq_true.mp representation c m
  rcases Bool.or_eq_true_iff.mp e with no|hit
  · have := of_decide_eq_true no;omega
  obtain ⟨d,mem,idx⟩ := List.any_eq_true.mp hit
  have ok := List.all_eq_true.mp reserves d mem
  simp only [qualifies,beq_iff_eq.mp idx,find,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨d,ok.1.1,ok.1.2,ok.2.1.1,ok.2.1.2.1,ok.2.1.2.2,ok.2.2⟩

theorem rejectThree (h : Eligible q rs b) (a : Account q w ks s ell)
    (three : cycleCost w=3) (count : 3 ≤ ks.length)
    (mem : u ∈ ks) (long : 29 ≤ openCost u) : Cuts.score u < 7 :=
  rejectAt book a (threeScope h a.mem three) count mem long
end Seven.LowHigh

end

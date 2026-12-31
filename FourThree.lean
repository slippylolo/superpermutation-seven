import FourEvidence
import ShortPay
import FourSwapOK
import FourCardsP
import FourCardsA
import FourCardsT
import ThreeResult
import ClaimFocus

section

namespace Seven.LowFour
open Cuts Cuts.Early.Interval Cuts.Early.Whole Cuts.Early.LossTest ClassTree
set_option maxHeartbeats 1000000

theorem demand (ct : Account q w ks s ell) (light : Cuts.light w 2) (large : Scope q w)
    (mem : u ∈ ks) (count : 4 ≤ ks.length)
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
  have credit := plus.credit kernel ok (each w (List.mem_append_right _ ct.mem)) sp sz light large ct.loss
    (by
      have hh := (Losses137.profile ct).2.2
      have := ct.loss
      have := ct.restLoss
      have := ct.restCost
      omega)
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
    have le := Int.mul_le_mul_of_nonneg_right (show 3 ≤ (other.length:Int) by omega)
      (show 0 ≤ U-M by omega)
    rw [Int.mul_sub (other.length:Int),Int.mul_comm (other.length:Int) U] at le
    rw [show (ks.length:Int)=(other.length:Int)+1 by omega]
    simp only [target,Int.mul_sub,Int.mul_add,Int.mul_zero,Int.mul_one] at *
    omega

open Prefix Dense Reflection
def Required (k : Nat) (z : List Row) :=
  ∀ p a U M, within a (states z) → Prices p a U M → Bonus p a U M → target p U M k 0 ≤ Cuts.Early.Interval.surplus p U z

theorem required (ct : Account q cw ks s ell) (light : Cuts.light cw 2) (large : Scope q cw)
    (mem : u ∈ ks) (count : 4 ≤ ks.length) (v : Dense.Valid w) (repr : states w = u)
    (cost : openCost u = w.length) (dir : z=w ∨ z=Dense.back w) : Required 2 z := by
  intro p a U M sub ok plus
  rcases dir with E|E
  · rw [E,repr] at sub
    simpa [E,Cuts.Early.Interval.surplus,repr,cost] using demand ct light large mem count sub ok plus
  · rw [E,Dense.states_back v.sizes,repr] at sub
    change within a (flip u) at sub
    have backSub : within (flip a) u := by
      intro i hi
      have t := sub _ ((hit_flip _ _).mp hi)
      simpa [hit_flip] using t
    have backTest : Prices (MovePrice.reflected p) (flip a) U M := by
      refine ⟨ok.scale,ok.limit,MovePrice.transport_flip ?_⟩
      exact ok.test.replace (by simp [hit_flip])
    have paid := demand ct light large mem count backSub backTest (Bonus.backwards plus)
    rw [target,MovePrice.full_flip,MovePrice.value_flip,cost] at paid
    rw [E,Cuts.Early.Interval.surplus,Dense.states_back v.sizes,repr,Dense.back_length]
    exact paid
end Seven.LowFour

end

section

namespace Seven.LowFour
open ClassTree Prefix Dense Cuts.Early.Interval BridgePrice

def enough (k : Nat) (l m r : List Row) :=
  ∃ p U M, Prices p (states l ++ states r) U M ∧ Bonus p (states l ++ states r) U M ∧
    surplus p U m < target p U M k (l.length + r.length)

def shortEnds := ∀ k z l f b r m, Case k z l f b r → r.length ≤ 20 →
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
    (ok : c.payable = true) (cap : hasTest c = true) (yes : gate z c dir = true) :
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
  refine ⟨price c.p,c.unit,c.cap,prices,Bonus.ofTests c cap fixed ok prices,?_⟩
  rw [←c.full] at yes
  exact sound c.p dir con hp prices (by omega) yes

def BoundedPairs := ∀ i ∈ Pairs.approved, ∃ (c : WholeGate.Code) (dir : Bool),
    c.payable = true ∧ hasTest c = true ∧ gate (Pairs.decode i) c dir = true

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
    (caps : cs.all hasTest = true) : shortEnds := by
  apply verifyBridges Pairs.tipSuccess Pairs.successful
  intro i h
  rw [←eq, List.mem_map] at h
  obtain ⟨c,mc,rfl⟩ := h
  exact ⟨c,c.mixed,List.all_eq_true.mp all c mc,List.all_eq_true.mp caps c mc,
    List.all_eq_true.mp pass c mc⟩

theorem shortPass : shortEnds :=
  bounded Tables.tableP (Tables.paid _ Tables.paidP) Tables.joinsP Tables.labelsP (combine _ LowFour.paidP Swap.paidP)
end Seven.LowFour

end

section

namespace Seven.LongScan
open Dense Prefix Cuts.Early.Interval

theorem gate_four {H : Int} (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (m : c.mask=rec.mask) (len : c.rows=rec.size)
    (prices : Prices (price c.p) (states a) c.unit c.cap)
    (plus : LowFour.Bonus (price c.p) (states a) c.unit c.cap)
    (high : rec.mode=3 → Ends.D l ≤ H)
    (comp : gate c (task rec H) best steps=true) :
    LowFour.StrongArms k b a e := by
  refine ⟨price c.p,c.unit,c.cap,prices,plus,?_⟩
  rw [←cashF,←cashF,Cuts.Early.Interval.target,c.full,ready.rows,←len]
  change cash c false b+cash c false e < LongScan.target c k
  apply Int.lt_of_not_ge
  intro paid
  let q := task rec H
  let B := table c true
  let F := table c false
  let hb := ceiling B c.mask steps
  let hf := ceiling F c.mask steps
  simp only [gate,prepared_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at comp
  obtain ⟨⟨backscan,one⟩,two⟩ := comp
  have hi := v.hi
  rw [v.cuts.right,List.length_append,List.length_append,ready.rows,←len] at hi
  have accept := (signs ready v high).2
  have maxB : rec.mode=1 → cash c false b ≤ best := by
    intro mode
    apply Int.le_of_not_gt
    intro gt
    rcases backscan with no|scan
    · exact no mode
    let A := estimate B hb best
    have yes : allowed A.allow 0 (back b) := by
      intro p u eq _
      have h := accept p u eq
      simp only [A,estimate,Rule.allow,↓reduceIte,decide_eq_true_eq];omega
    have need : A.need ≤ 0+cash c false b := by change best+1 ≤ _;omega
    have cv : covered c.mask c.mask (ids false e) := fun _ h=>.inl h
    obtain ⟨_,_,_,bad⟩ := backChecked ready v m prices cv A rfl (steps:=steps) rfl yes
      (show b.length ≤ 136-c.rows by omega) need scan
    exact Bool.noConfusion bad
  have check : test c q best B F hb hf (menus F c.mask hf) k=true := by
    rcases (bounds v).1 with hk|hk <;> rw [hk]
    · exact one
    · exact two
  obtain ⟨U,Y,cv,st⟩ := frontChecked ready v m len prices high paid maxB check
  let A := leftRule B hb q k (LongScan.target c k)
  have yes : allowed A.allow 0 (back b) := by
    intro p u eq _
    have h := accept p u eq
    simp only [A,leftRule,q,Rule.allow,↓reduceIte,decide_eq_true_eq];omega
  let D := rec.drift+Ends.D e
  let n := c.rows+e.length
  have need : A.need ≤ cash c false e+cash c false b := by change LongScan.target c k ≤ _;omega
  have no : ¬(n<21 ∨ D<minD k ∨ k=1 ∧ D+136<160) := by
    obtain ⟨_,floor,gain⟩ := bounds v
    have neg := v.cuts.before [] b rfl
    rw [v.cuts.right] at floor gain
    simp only [Ends.D_append,List.length_append,ready.rows,ready.drift,←len] at floor gain large
    dsimp only [D,n]
    by_cases solo : k=1 <;> omega
  have scan : scan A (leftStop c q k D) (136-n) (Index.reverse 0) U (cash c false e) 0 n 0=true := by
    exact (Bool.or_eq_true_iff.mp st).resolve_left (fun bad=>no (of_decide_eq_true bad))
  obtain ⟨u,y,low,bad⟩ := backChecked ready v m prices cv A rfl (steps:=steps) rfl yes
    (show b.length ≤ 136-n by dsimp [n];omega) need scan
  exact (stopRegion ready len v large low).2 bad

theorem validWith_four (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (m : c.mask=rec.mask) (len : c.rows=rec.size)
    (s : LowFour.hasTest c) (pay : c.payable=true) (zero : c.excess=0)
    (ok : validWith c rec best steps=true) :
    LowFour.StrongArms k b a e := by
  obtain ⟨lim,test⟩ := c.paid pay (fix_of_ready c ready m)
  rw [zero] at test
  have prices : Prices (price c.p) (states a) c.unit c.cap := ⟨by omega,by omega,test⟩
  apply gate_four c ready v large m len prices
    (LowFour.Bonus.ofTests c s (fix_of_ready c ready m) pay prices) _ ok
  intro md
  have em : e=[] := by rcases ready.scope with a|a <;> grind
  have le := v.longer
  rw [em,List.append_nil,ready.rows] at le
  exact height_bound (v.cuts.left ▸ v.valid).parts.1 le

theorem valid_four (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (m : c.mask=rec.mask) (len : c.rows=rec.size)
    (s : LowFour.hasTest c) (pay : c.payable=true) (zero : c.excess=0)
    (ok : valid c rec=true) :
    LowFour.StrongArms k b a e :=
  validWith_four c ready v large m len s pay zero (steps:=4)
    (best:=propose c (task rec (height rec.size)) (prepared c true)
      (ceilings (prepared c true) c.mask 4).read) ok
end Seven.LongScan

end

section

namespace Seven.LowFour
open WholeGate Prefix Cuts.Early.Interval
set_option maxHeartbeats 1000000

theorem normal (h : Case k z l f b t) (sz : 21 ≤ t.length)
    (first : ∀ r rs, t=r::rs → Index.vId r.1 = 0) :
    ∃ a e, t=a++e ∧ StrongArms k b a e := by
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
  exact ⟨a,e,rfl,LongScan.valid_four c ready h sz yes.1.2.2 yes.1.2.1
    (List.all_eq_true.mp (combine Tables.allPaths (Tables.allBoth _ _ _ LowFour.paidA LowFour.paidT) Swap.paidAT) c mc) (List.all_eq_true.mp all c mc) yes.1.1 yes.2⟩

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

theorem arms (c : Case k z l f b t) (long : Ends.Long t) :
    ∃ a e, t=a++e ∧ StrongArms k b a e := by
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
    obtain ⟨a,e,split,ok⟩ := normal (c.rename P) (by simpa [permute] using len) start
    refine ⟨permute P.symm a,permute P.symm e,undo P split,rename P ?_⟩
    simpa [permute,List.map_map,Function.comp_def] using ok
end Seven.LowFour

end

section

namespace Seven.LowFour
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

theorem rejectCase (c : Case k z l f b t)
    (cases : Ends.Long t ∨ (t.length ≤ 20 ∧ ∃ m, Ends.Bridge z l f b t m))
    (need : Required k z) : False := by
  rcases cases with long|⟨short,m,j⟩
  · obtain ⟨a,e,split,pass⟩ := arms c long
    rw [c.cuts.right,split,←List.append_assoc] at need
    exact noArms need pass
  · rw [(j.parts c.cuts c.valid).1] at need
    exact noBridge need (shortPass _ _ _ _ _ _ _ c short j)

theorem rejectAt (a : Account q cyc ks s ell) (light : Cuts.light cyc 2) (heavy : Scope q cyc)
    (count : 4 ≤ ks.length) (mem : u ∈ ks) (lo : 29 ≤ openCost u) :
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
  exact (rejectCase c d.cases (required a light heavy mem count v repr cost d.direction)).elim

theorem rejectLong (a : Account q cyc ks s ell) (light : Cuts.light cyc 2) (lo : 14 ≤ cycleCost cyc)
    (count : 4 ≤ ks.length) (mem : u ∈ ks) (long : 29 ≤ openCost u) :
    Cuts.score u ≤ 0 :=
  rejectAt a light (.inl (.inl lo)) count mem long

theorem rejectHigh (a : Account q cyc ks s ell) (light : Cuts.light cyc 2) (lo : 4 ≤ cycleCost cyc)
    (high : 5 ≤ Micro.loss cyc) (count : 4 ≤ ks.length) (mem : u ∈ ks) (long : 29 ≤ openCost u) :
    Cuts.score u ≤ 0 :=
  rejectAt a light (.inl (.inr ⟨lo,high⟩)) count mem long
end Seven.LowFour

end

section

namespace Seven.LowFour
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
  exact .inr ⟨three,v,y,mate,perm,no⟩

theorem rejectBad (h : Eligible q rs b) (a : Account q w ks s ell)
    (bad : ¬ Micro.smallProfile w) (count : 4 ≤ ks.length)
    (mem : u ∈ ks) (long : 29 ≤ openCost u) : Cuts.score u ≤ 0 := by
  have lim := Int.le_of_eq h.2.2.1
  have lb := h.2.2.2.1
  have light := (Micro.noHeavy q lim lb).2 w a.mem
  apply rejectAt a light _ count mem long
  have := a.cost
  have not2 := Two.eligible h a.mem
  by_cases three : cycleCost w=3
  · exact threeScope h a.mem three
  by_cases high : 5 ≤ Micro.loss w
  · exact .inl (.inr ⟨by omega,high⟩)
  rcases ZeroLoss.alternatives q lim lb a.mem (by omega) a.loss (by omega) with large|small
  · exact .inl (.inl large.1)
  · exact (bad (by unfold Micro.smallProfile;omega)).elim
end Seven.LowFour

end

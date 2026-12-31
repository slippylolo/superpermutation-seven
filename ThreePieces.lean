import FewCases
import FewCover
import FiveGate
import ShortPay
import FiveCardsP
import FiveCardsA
import FiveCardsT
import SixCap
import BandBound
import SixPoint
import LargeLift
import SixCover
import FiveCases
import FiveCover
import FourthPrice
import FourThree

section

namespace Seven.Cost137.Few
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
    exact ⟨p,eq,Sprint.sound p (List.all_eq_true.mp paid p mem),ok⟩
end Seven.Cost137.Few

end

section

namespace Seven.LowFive
open Cuts Cuts.Early.Interval Cuts.Early.Whole Cuts.Early.LossTest ClassTree
set_option maxHeartbeats 1000000

theorem demand (ct : Account q w ks s ell) (light : Cuts.light w 2) (large : Applies w)
    (mem : u ∈ ks) (count : 5 ≤ ks.length)
    (sub : within a u) (ok : Prices p a U M) (plus : bonus p a U M) :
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
  have credit := plus w (each w (List.mem_append_right _ ct.mem)) sp sz light large ct.loss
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
    have le := Int.mul_le_mul_of_nonneg_right (show 4 ≤ (other.length:Int) by omega)
      (show 0 ≤ U-M by omega)
    rw [Int.mul_sub (other.length:Int),Int.mul_comm (other.length:Int) U] at le
    rw [show (ks.length:Int)=(other.length:Int)+1 by omega]
    simp only [target,Int.mul_sub,Int.mul_add,Int.mul_zero,Int.mul_one] at *
    omega

open Prefix Dense Reflection
def Required (k : Nat) (z : List Row) :=
  ∀ p a U M, within a (states z) → Prices p a U M → bonus p a U M → target p U M k 0 ≤ Cuts.Early.Interval.surplus p U z

theorem required (ct : Account q cw ks s ell) (light : Cuts.light cw 2) (large : Applies cw)
    (mem : u ∈ ks) (count : 5 ≤ ks.length) (v : Dense.Valid w) (repr : states w = u)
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
    have paid := demand ct light large mem count backSub backTest (bonusFlip plus)
    rw [target,MovePrice.full_flip,MovePrice.value_flip,cost] at paid
    rw [E,Cuts.Early.Interval.surplus,Dense.states_back v.sizes,repr,Dense.back_length]
    exact paid
end Seven.LowFive

end

section

namespace Seven.LowFive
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
    (ok : c.payable = true) (cap : screen c = true) (yes : gate z c dir = true) :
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
    c.payable = true ∧ screen c = true ∧ gate (Pairs.decode i) c dir = true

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
    (caps : cs.all screen = true) : shortEnds := by
  apply verifyBridges Pairs.tipSuccess Pairs.successful
  intro i h
  rw [←eq, List.mem_map] at h
  obtain ⟨c,mc,rfl⟩ := h
  exact ⟨c,c.mixed,List.all_eq_true.mp all c mc,List.all_eq_true.mp caps c mc,
    List.all_eq_true.mp pass c mc⟩

theorem shortPass : shortEnds :=
  bounded Tables.tableP (Tables.paid _ Tables.paidP) Tables.joinsP Tables.labelsP LowFive.paidP
end Seven.LowFive

end

section

namespace Seven.LongScan
open Dense Prefix Cuts.Early.Interval

theorem gate_five {H : Int} (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (m : c.mask=rec.mask) (len : c.rows=rec.size)
    (prices : Prices (price c.p) (states a) c.unit c.cap)
    (plus : LowFive.bonus (price c.p) (states a) c.unit c.cap)
    (high : rec.mode=3 → Ends.D l ≤ H)
    (comp : gate c (task rec H) best steps=true) :
    LowFive.strongArms k b a e := by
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

theorem validWith_five (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (m : c.mask=rec.mask) (len : c.rows=rec.size)
    (s : LowFive.screen c) (pay : c.payable=true) (zero : c.excess=0)
    (ok : validWith c rec best steps=true) :
    LowFive.strongArms k b a e := by
  obtain ⟨lim,test⟩ := c.paid pay (fix_of_ready c ready m)
  rw [zero] at test
  have prices : Prices (price c.p) (states a) c.unit c.cap := ⟨by omega,by omega,test⟩
  apply gate_five c ready v large m len prices
    (LowFive.ofScreen c s (fix_of_ready c ready m) pay prices) _ ok
  intro md
  have em : e=[] := by rcases ready.scope with a|a <;> grind
  have le := v.longer
  rw [em,List.append_nil,ready.rows] at le
  exact height_bound (v.cuts.left ▸ v.valid).parts.1 le

theorem valid_five (c : WholeGate.Code) (ready : Lead.Ready rec b a e)
    (v : Case k z l f b (a++e)) (large : 21 ≤ (a++e).length)
    (m : c.mask=rec.mask) (len : c.rows=rec.size)
    (s : LowFive.screen c) (pay : c.payable=true) (zero : c.excess=0)
    (ok : valid c rec=true) :
    LowFive.strongArms k b a e :=
  validWith_five c ready v large m len s pay zero (steps:=4)
    (best:=propose c (task rec (height rec.size)) (prepared c true)
      (ceilings (prepared c true) c.mask 4).read) ok
end Seven.LongScan

end

section

namespace Seven.LowFive
open WholeGate Prefix Cuts.Early.Interval
set_option maxHeartbeats 1000000

theorem normal (h : Case k z l f b t) (sz : 21 ≤ t.length)
    (first : ∀ r rs, t=r::rs → Index.vId r.1 = 0) :
    ∃ a e, t=a++e ∧ strongArms k b a e := by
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
  exact ⟨a,e,rfl,LongScan.valid_five c ready h sz yes.1.2.2 yes.1.2.1
    (List.all_eq_true.mp (Tables.allBoth _ _ _ LowFive.paidA LowFive.paidT) c mc) (List.all_eq_true.mp all c mc) yes.1.1 yes.2⟩

theorem rename (P : Rename.Perm)
    (h : strongArms k (permute P b) (permute P a) (permute P e)) : strongArms k b a e := by
  obtain ⟨p,U,M,ok,plus,s⟩ := h
  rw [Rename.states_map] at ok plus
  refine ⟨Rename.pull P p,U,M,ok.rename P,bonusRename P plus,?_⟩
  simpa [surplus,target,permute,Rename.full_map,Rename.value_map] using s

private theorem undo (P : Rename.Perm) (e : permute P w = a++b) :
    w = permute P.symm a ++ permute P.symm b := by
  have := congrArg (List.map (Rename.row P.symm)) e
  simpa only [permute,Rename.rows_left,List.map_append] using this

theorem arms (c : Case k z l f b t) (long : Ends.Long t) :
    ∃ a e, t=a++e ∧ strongArms k b a e := by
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
end Seven.LowFive

end

section

namespace Seven.LowFive
open Prefix Cuts.Early.Interval Cuts.Early.LossTest Cuts.Early.Whole ClassTree
private theorem target_add (p : K → Nat) (U M : Int) (k R : Nat) :
    target p U M k R = target p U M k 0 + U*(R:Int) := by
  simp only [target,Int.mul_sub,Int.natCast_zero,Int.mul_zero]; omega

theorem noArms (need : Required k (b++a++e)) : ¬ strongArms k b a e := by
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

theorem rejectAt (a : Account q cyc ks s ell) (light : Cuts.light cyc 2) (heavy : Applies cyc)
    (count : 5 ≤ ks.length) (mem : u ∈ ks) (lo : 29 ≤ openCost u) :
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

theorem rejectLong (a : Account q cyc ks s ell) (light : Cuts.light cyc 2) (lo : 7 ≤ cycleCost cyc)
    (count : 5 ≤ ks.length) (mem : u ∈ ks) (long : 29 ≤ openCost u) :
    Cuts.score u ≤ 0 :=
  rejectAt a light (.inl lo) count mem long

theorem rejectHigh (a : Account q cyc ks s ell) (light : Cuts.light cyc 2) (lo : 3 ≤ cycleCost cyc)
    (high : 5 ≤ Micro.loss cyc) (count : 5 ≤ ks.length) (mem : u ∈ ks) (long : 29 ≤ openCost u) :
    Cuts.score u ≤ 0 :=
  rejectAt a light (.inr ⟨lo,high⟩) count mem long
end Seven.LowFive

end

section

namespace Seven.Cost137.Six
open ClassTree LowLoss.Band Dense WholeGate

theorem charged (c : Code) (fee : Nat) (key : c.fixed a) (pay : c.payable=true)
    (check : checkWith c (region fee) = true) (m d : Int)
    (types : (14 ≤ m ∧ 0 ≤ d) ∨ (3 ≤ m ∧ 5 ≤ d)) :
    Spending (price c.p) a c.unit fee m d := by
  intro w one sp sz light lo hi loss
  unfold Payment.newValue
  by_cases pos : 0 ≤ Payment.value (price c.p) w - (c.unit:Int)*(cycleCost w-1)
  · have a := checkWith_ok c key pay check sp sz light one (by omega) hi pos
    simp only [region,decide_eq_true_eq] at a
    unfold Micro.loss at loss
    omega
  · omega
end Seven.Cost137.Six

end

section

namespace Seven.Cost137.Six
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

def readyPrice : Prop :=
  ∀ c ∈ Tables.tableW, c.payable=true → c.mixed=true →
    ∃ p : Code, alike c p = true ∧ p.payable=true ∧ fits p=true

def canCharge (w : List V) := 14 ≤ cycleCost w ∨ 3 ≤ cycleCost w ∧ 5 ≤ Micro.loss w

theorem exactReject (all : readyPrice)
    (a : Account q w ks s ell) (re : ks.Perm (fix++rest))
    (light : Cuts.light w 2) (big : canCharge w) (n : 6 ≤ ks.length)
    (z : Shape) (hit : z ∈ singles ++ pairs) (P : Rename.Perm)
    (mask : ∀ i, z.mask.testBit (Index.cId i) = true ↔
       hits cls (fix.flatten.map (Rename.state P)) i)
    (nr : (z.rows:Int) = total openCost fix) (nm : z.pieces = fix.length)
    (maxCost : s ≤ allowed z.pieces z.score) : False := by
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
  rw [m,y] at maxCost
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
  let room := room6 p p.total (allowed p.pieces p.score)
  have bill (B : Int) (h : B < room)
      (credit : atMostOne cls fix.flatten w →
        Payment.newValue v w ≤ (p.unit:Int)*(cycleCost w-1)+B) : False := by
    apply paidReject a re test (by omega) (by omega) (by omega) credit
    rw [full,←nm,←nr,m,r]
    have fee := Int.mul_le_mul_of_nonneg_right maxCost (show 0≤(p.excess:Int) by omega)
    have k := Int.mul_nonneg (show 0≤(ks.length:Int)-6 by omega)
      (show 0≤(p.unit:Int)-p.cap by omega)
    rw [Int.mul_sub,Int.sub_mul,Int.sub_mul,Int.mul_comm (ks.length:Int) (p.unit:Int)] at k
    unfold room room6 at h
    simp only [Int.mul_sub,Int.mul_add,Int.sub_mul] at *
    omega
  obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree w a.mem
  simp only [fits,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at checked
  rcases checked with plain | ⟨pos,scan⟩
  · exact bill _ plain (closing sp sz (by have := a.cost;omega) test (by omega) (by omega))
  · change 0 < room at pos
    have bound : cycleCost w ≤ 72 := by have := a.costBound;have := a.loss;omega
    apply bill ((room-1).toNat:Int) (by omega)
    have ty : (14 ≤ cycleCost w ∧ 0 ≤ Micro.loss w) ∨
        (3 ≤ cycleCost w ∧ 5 ≤ Micro.loss w) := by
      rcases big with b|b
      · exact .inl ⟨b,a.loss⟩
      · exact .inr b
    have h := charged p (room-1).toNat key pay scan (cycleCost w) (Micro.loss w) ty
    exact fun one => (h.back x rev).rename P w one sp sz light (by omega) bound (by omega)

theorem notMedium (all : readyPrice)
    (a : Account q w ks s ell) (light : Cuts.light w 2)
    (sz : canCharge w) (n : 6 ≤ ks.length)
    (mem : u ∈ ks) (h : medium u) (maxCost : s ≤ allowed 1 (score u).toNat) : False := by
  obtain ⟨P,z,hit,m,r,v,mask⟩ := Required.medium _ (a.cut.allGood u mem) h.1 h.2.1 h.2.2
  obtain ⟨l,t,eq⟩ := List.append_of_mem mem
  have re : ks.Perm ([u]++(l++t)) := by rw [eq];exact List.perm_middle
  exact exactReject all a re light sz n z (List.mem_append_left _ hit) P (by simpa using mask)
    (by simpa [total] using r) m (by rw [m,show z.score=(score u).toNat by omega]; exact maxCost)

theorem isolated (all : readyPrice)
    (a : Account q w ks s ell) (light : Cuts.light w 2)
    (sz : canCharge w) (n : 6 ≤ ks.length) (maxCost : s ≤ 15) : separate ks := by
  intro u v rest re tu tv
  have gu := a.cut.allGood u (re.mem_iff.mpr (by simp))
  have gv := a.cut.allGood v (re.mem_iff.mpr (by simp))
  have perm : q.p.Perm ((u++v)++rest.flatten) := by
    simpa [a.cut.flatten,List.append_assoc] using re.flatten
  have sp := (perm.map cls).nodup_iff.mp q.distinct
  rw [List.map_append] at sp
  obtain ⟨P,z,hit,m,r,_,mask⟩ := Required.pair _ _ gu gv (List.pairwise_append.mp sp).1 tu tv
  exact exactReject (fix:=[u,v]) (rest:=rest) all a re light sz n z
    (List.mem_append_right _ hit) P (by simpa using mask) (by simpa [total] using r) m
    (by rw [m];unfold allowed;repeat' first | omega | split)
end Seven.Cost137.Six

end

section

namespace Seven.Cost137.Six
open ClassTree Cuts Cuts.Early Cuts.Early.LossTest Low HighLoss

private theorem broadMinimum (ks : Strings) (g : ∀ u ∈ ks, good u) :
    -2*(ks.length:Int) ≤ total broad ks := by
  induction ks with
  | nil => simp [total]
  | cons x xs ih =>
    have low := (widePoint (g x (.head _))).1
    have := ih (fun u m => g u (.tail _ m))
    simp only [total_cons,List.length_cons]
    omega

theorem six (all : readyPrice) (a : Account q w ks s l)
    (light : Cuts.light w 2) (k : 6 ≤ ks.length) (sz : canCharge w)
    (big : 26 ≤ cycleCost w + 4*Micro.loss w)
    (nl : ∀ u ∈ ks, 29 ≤ openCost u → score u ≤ 0) : False := by
  have c : 3 ≤ cycleCost w := by unfold canCharge at sz;omega
  have charges := a.charges
  have earn := a.gains
  have totalScore := a.scores
  have sd := a.restCost
  have ld := a.restLoss
  have d := a.loss
  have basic := broadMinimum _ a.cut.allGood
  rw [sumBroad] at basic
  have ample : s ≤ 25 := by omega
  have top (u : List V) (m : u ∈ ks) : score u ≤ 6 := by
    apply Int.le_of_not_gt
    intro over
    rcases classify (a.cut.allGood u m) (nl u m) (by omega) with t|med
    · unfold tiny at t;omega
    exact notMedium all a light sz k m med (by unfold allowed;rw [ite_eq_left (by omega)];exact ample)
  have totals := points ks (fun u m => ⟨a.cut.allGood u m,top u m⟩)
  have limit : s ≤ 15 := by omega
  have sep := isolated all a light sz k limit
  have bound (t : Int) (tt : 0 ≤ t) (hi : t ≤ 3)
      (full : ∀ y : Nat, t < (y:Int) → s ≤ allowed 1 y) :
      total score ks ≤ t*(ks.length:Int)+3-t := by
    have v (u : List V) (m : u ∈ ks) (v : t < score u) : tiny u := by
      rcases classify (a.cut.allGood u m) (nl u m) (by omega) with hit|med
      · exact hit
      exact (notMedium all a light sz k m med (full _ (by omega))).elim
    have h := scoreBound v sep hi
    omega
  by_cases first : s ≤ 5
  · have h := bound 0 (by omega) (by omega) (by
      intro y high;unfold allowed; repeat' first | omega | split)
    omega
  by_cases next : s ≤ 14
  · have h := bound 1 (by omega) (by omega) (by
      intro y high;unfold allowed; repeat' first | omega | split)
    omega
  have h := bound 2 (by omega) (by omega) (by
    intro y high;unfold allowed; repeat' first | omega | split)
  omega
end Seven.Cost137.Six

end

section

namespace Seven.Cost137.Six
open Special WholeGate
theorem available : readyPrice := by
  intro c m pay flag
  have ok := List.all_eq_true.mp accepted.2 c m
  simp only [accept,flag,Bool.not_true,Bool.false_or,Bool.or_eq_true] at ok
  rcases ok with hit|fresh
  · obtain ⟨p,mem,eq⟩ := List.any_eq_true.mp hit
    exact ⟨p,eq,Sprint.sound p (List.all_eq_true.mp paid p mem),
      List.all_eq_true.mp accepted.1 p mem⟩
  · exact ⟨c,by simp [alike],pay,fresh⟩
end Seven.Cost137.Six

end

section

namespace Seven.Cost137.Fifth
open WholeGate
theorem available : readyPrice := by
  intro c m pay flag
  have ok := List.all_eq_true.mp accepted.2 c m
  simp only [accept,flag,Bool.not_true,Bool.false_or,Bool.or_eq_true] at ok
  rcases ok with hit|fresh
  · obtain ⟨p,mem,eq⟩ := List.any_eq_true.mp hit
    exact ⟨p,eq,Sprint.sound p (List.all_eq_true.mp paid p mem),
      List.all_eq_true.mp accepted.1 p mem⟩
  · exact ⟨c,by simp [Six.alike],pay,fresh⟩
end Seven.Cost137.Fifth

end

section

namespace Seven.Cost137
open ClassTree Cuts Cuts.Early.LossTest

theorem fourPieces (h : Reflection.Eligible q rs b) (a : Account q w ks s l)
    (sz : Fifth.canCharge w) (big : 26 ≤ cycleCost w + 4*Micro.loss w) :
    ks.length ≤ 4 := by
  have light := (Micro.noHeavy q (Int.le_of_eq h.2.2.1) h.2.2.2.1).2 _ a.mem
  by_cases many : 5 ≤ ks.length
  · have cover : LowFive.Applies w := by unfold LowFive.Applies Fifth.canCharge at *;omega
    have nl := fun u (m : u∈ks) => LowFive.rejectAt a light cover many m
    by_cases eq : ks.length=5
    · exact (Fifth.five Fifth.available a light eq sz big nl).elim
    · exact (Six.six Six.available a light (by omega) sz big nl).elim
  · omega
end Seven.Cost137

end

section

namespace Seven.Cost137
open ClassTree Cuts Cuts.Early.LossTest
def LongPositive (ks : Strings) := ∃ u ∈ ks, 29 ≤ openCost u ∧ 0 < score u

theorem mandatory (h : Reflection.Eligible q rs b) (a : Account q w ks s l)
    (sz : Fifth.canCharge w) (big : 26 ≤ cycleCost w + 4*Micro.loss w) :
    ks.length ≤ 4 ∧ LongPositive ks := by
  have light := (Micro.noHeavy q (Int.le_of_eq h.2.2.1) h.2.2.2.1).2 _ a.mem
  have top := fourPieces h a sz big
  refine ⟨top,Classical.byContradiction (fun no => ?_)⟩
  have nl (u : List V) (m : u∈ks) (high : 29 ≤ openCost u) : score u ≤ 0 :=
    Int.le_of_not_gt (fun g => no ⟨u,m,high,g⟩)
  by_cases eq : ks.length=4
  · exact Fourth.four Fourth.available a light eq sz big nl
  by_cases few : ks.length=2 ∨ ks.length=3
  · exact Few.few (Few.available few) a light few rfl sz big nl
  have earn := a.gains
  have totalScore := a.scores
  have sd := a.restCost
  have ld := a.restLoss
  have d := a.loss
  match ks with
  | [u] =>
    simp [total] at earn totalScore
    have z := nl u (by simp)
    have := Few.ten (a.cut.allGood u (by simp)) (by omega)
    omega
  | [] => simp [total] at earn;omega
  | _::_::_ => simp only [List.length_cons] at top eq few;omega
end Seven.Cost137

end

section

namespace Seven.Cost137
open ClassTree Cuts Cuts.Early.LossTest

theorem threePieces (h : Reflection.Eligible q rs b) (a : Account q w ks s l)
    (bad : ¬ Micro.smallProfile w) (sz : Fifth.canCharge w)
    (big : 26 ≤ cycleCost w + 4*Micro.loss w) :
    ks.length ≤ 3 ∧ LongPositive ks := by
  have v := (mandatory h a sz big).2
  refine ⟨?_,v⟩
  apply Nat.le_of_not_gt
  intro count
  obtain ⟨u,m,large,pos⟩ := v
  have no := LowFour.rejectBad h a bad (by omega) m large
  omega
end Seven.Cost137

end

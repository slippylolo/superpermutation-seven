import Raised
import RaisedSound
import SevenPlus.LeadRows
import CycleNumeric
import SevenPlus.BridgeLimit
import SevenPlus.BridgeParts
import Guide
import HighSound
import PositiveTests

section

namespace Seven.PositiveBridge.High.One
open Fast

abbrev Gift := Nat → Nat → Nat
def atRow (g : Gift) (r : Row) := g r.1 r.2
def extra (g : Gift) : List Row → Nat
  | [] => 0
  | x::xs => max (atRow g x) (extra g xs)

def bonus (f : WholeGate.Code) (v : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => max (f.score - f.p (Index.cls v)) (bonus f (Index.turn v) k)

def step (t : Table) (g : Gift) (go : Fast.Search) (v used score a k : Nat) :=
  let r := t.get v k
  let b := max a (g v k)
  let s := score + r.pay + (b-a)
  if s ≤ t.unit || !r.distinct || used &&& r.mask != 0 then true else
    decide (s-t.unit ≤ t.m) &&
    all5 fun i=>go (t.next r.last i) (used ||| r.mask) (s-t.unit) b

def walk (t : Table) (g : Gift) : Nat → Fast.Search
  | 0,_,_,_,_ => false
  | n+1,v,used,score,a =>
    (List.range 6).all fun k => step t g (walk t g n) v used score a (k+1)

def checked (f : WholeGate.Code) :=
  let g := bonus f
  let g' := Sole.read (Sole.grid 7 g) g
  let t := Sole.stored f.ordinary
  (List.range 5040).all fun v=>walk t g' 720 v 0 0 0
end Seven.PositiveBridge.High.One

end

section

namespace Seven.PositiveBridge.High.One
open Fast

def bounded (t : Table) (g : Gift) (xs : Path) :=
  payments t xs + extra g xs ≤ xs.length*t.unit+t.m

def suffixes (t : Table) (g : Gift) (xs : Path) :=
  ∀ l z, xs=l++z → bounded t g z

theorem arm (t : Table) (g : Gift) (fuel used gas d : Nat) (r : Row) (rs : Path)
    (h : walk t g fuel r.1 used gas d = true)
    (hv : valid t (r::rs)) (clearMask : ∀ a ∈ r::rs, used &&& (info t a).mask = 0)
    (later : suffixes t g rs) :
    gas + payments t (r::rs) + (extra g (r::rs)-d) ≤ (r::rs).length*t.unit+t.m := by
  induction fuel generalizing r rs used gas d with
  | zero => simp [walk] at h
  | succ fuel ih =>
    rw [payments_cons,List.length_cons,Nat.succ_mul,extra]
    let b := max d (atRow g r)
    let s := gas + (info t r).pay + (b-d)
    by_cases small : s ≤ t.unit
    · have tail := later [] rs rfl
      unfold bounded at tail
      omega
    · obtain ⟨_,pos,le,nd,_⟩ := hv.1 r (by simp)
      have pass := List.all_eq_true.mp h (r.2-1) (List.mem_range.mpr (by omega))
      rw [show r.2-1+1=r.2 by omega] at pass
      have disj := clearMask r (.head _)
      change (if decide (s ≤ t.unit) || !(info t r).distinct || used &&& (info t r).mask != 0
          then true else decide (s-t.unit ≤ t.m) &&
          all5 fun i=>walk t g fuel (t.next (info t r).last i)
            (used ||| (info t r).mask) (s-t.unit) b) = true at pass
      simp [small,nd,disj] at pass
      cases rs with
      | nil =>
        have := pass.1
        simp only [payments,List.map_nil,List.sum_nil,List.length_nil,Nat.zero_mul,extra]
        omega
      | cons a xs =>
        obtain ⟨i,hi,e⟩ := hv.2.2 [] r a xs rfl
        have node := all5_ok pass.2 i hi
        rw [e] at node
        have clean : ∀ x ∈ a::xs, (used ||| (info t r).mask) &&& (info t x).mask = 0 := by
          intro x hx
          rw [Nat.and_or_distrib_right,clearMask x (.tail _ hx),
            (List.pairwise_cons.mp hv.2.1).1 x hx]
          rfl
        have next := ih _ _ _ a xs node (tailValid hv) clean
          (fun l z eq => later (a::l) z (by simp [eq]))
        omega

theorem generic (t : Table) (g : Gift) (fuel : Nat)
    (ok : ∀ v, v < 5040 → walk t g fuel v 0 0 0 = true)
    (rs : Path) (hv : valid t rs) : suffixes t g rs := by
  induction rs with
  | nil =>
    intro l z eq
    have : z = [] := by
      cases l with
      | nil => exact eq.symm
      | cons a xs => cases eq
    simp [this,bounded,payments,extra]
  | cons r rs ih =>
    have later := ih (tailValid hv)
    intro l z eq
    cases l with
    | nil =>
      simp only [List.nil_append] at eq
      subst z
      have := arm t g fuel 0 0 0 r rs (ok _ (hv.1 r (by simp)).1) hv (by simp) later
      simpa only [bounded,Nat.zero_add,Nat.sub_zero] using this
    | cons a l =>
      exact later l z (List.cons.inj eq).2

end Seven.PositiveBridge.High.One

end

section

namespace Seven.PositiveBridge.High.One
open WholeGate ClassTree Dense Prefix

theorem bonusRow (f : Code) (v : V) (n : Nat) (cap : n ≤ 6)
    (hit : x ∈ visits (v,n)) :
    f.score - price f.p (cls x) ≤ bonus f (Index.vId v) n := by
  induction n generalizing v with
  | zero => simp [visits] at hit
  | succ n ih =>
    rw [visits_next v n (by omega)] at hit
    rw [bonus,Index.cls_eq,Index.turn_eq]
    rcases List.mem_cons.mp hit with e|m
    · subst x; exact Nat.le_max_left _ _
    · have i := ih _ (by omega) m
      omega

theorem bonusRows (f : Code) (h : Sizes rs) (hit : x ∈ states rs) :
    f.score - price f.p (cls x) ≤ extra (bonus f) (rs.map liftRow) := by
  induction rs with
  | nil => simp [states] at hit
  | cons r rs ih =>
    rw [states_cons,List.mem_append] at hit
    change _ ≤ max (bonus f (Index.vId r.1) r.2) (extra (bonus f) (rs.map liftRow))
    rcases hit with hit|hit
    · have b := bonusRow f r.1 r.2 (h r (.head _)).2 hit
      omega
    · have b := ih (fun t ht=>h t (.tail _ ht)) hit
      omega

theorem string (f : Code) (paid : f.payable) (extraCheck : checked f)
    (fixed : f.fixed a) (gd : Cuts.good w) (one : atMostOne cls a w) (hit : x ∈ w) :
    Payment.value (price f.p) w + f.score - price f.p (cls x) ≤
      (f.unit:Int)*openCost w + f.cap := by
  have zero : ∀ i, price f.p i = 0 → hits cls a i := by
    simp only [Code.payable,Bool.and_eq_true,List.all_eq_true,List.mem_range] at paid
    intro i h
    have e := paid.1.1.2 _ (Index.cId_lt i)
    rw [←fixed,←of_decide_eq_true e]
    exact beq_iff_eq.mpr h
  simp only [checked,Sole.stored_eq,Sole.read_eq,List.all_eq_true,List.mem_range] at extraCheck
  obtain ⟨rs,e,v,n⟩ := packGood gd
  rw [←e] at one hit
  have k := bonusRows f v.sizes hit
  have valid := liftValidF f.unit f.cap f.p _ rs v one zero
  have le := generic _ _ 720 extraCheck _ valid [] _ rfl
  unfold bounded at le
  rw [List.length_map] at le
  change Fast.payments (fwd f.unit f.cap f.p) (rs.map liftRow) +
    extra (bonus f) (rs.map liftRow) ≤ rs.length*f.unit+f.cap at le
  have t := paymentsF f.unit f.cap f.p rs v.sizes
  rw [e] at t
  rw [n,Int.mul_comm,←Int.natCast_mul]
  omega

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

theorem paid (f : Code) (original : f.payable) (no : f.excess = 0)
    (lift : checked f) (fixed : f.fixed a) :
    Paid (price f.p) a f.unit f.cap f.score := by
  obtain ⟨cap,t⟩ := f.paid original fixed
  rw [no] at t
  refine ⟨by omega,by omega,t,?_⟩
  intro w ne sp one
  obtain ⟨k,hk,least⟩ := leastFound (price f.p) (w.map cls) (by simpa using ne)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
  obtain ⟨ss,h⟩ := Cuts.openPartition w ne sp
  obtain ⟨s,hs,ms⟩ := List.mem_flatten.mp (h.flatten.symm ▸ hx)
  obtain ⟨l,r,eq⟩ := List.append_of_mem hs
  have perm : ss.Perm (s::(l++r)) := by rw [eq];exact List.perm_middle
  have on (s : List V) (m : s ∈ ss) :=
    Payment.pieceOne a w ss (by rw [h.flatten]) one s m
  have head := string f original lift fixed (h.allGood s hs) (on s hs) ms
  have tail := Payment.paySum (Payment.value (price f.p)) Cuts.charge (f.unit:Int) (l++r) (by
    intro u m
    have hm := perm.mem_iff.mpr (.tail _ m)
    have b := t.2.1 u (h.allGood u hm) (on u hm)
    rw [Cuts.charge,Int.mul_add];omega)
  have val := Payment.valueFlat (price f.p) ss
  rw [h.flatten,Payment.permSum _ perm,Payment.cons] at val
  have cost := h.cost
  change openCost w = Payment.sum Cuts.charge ss - 1 + _ at cost
  have total := Int.mul_le_mul_of_nonneg_left (show Payment.sum Cuts.charge ss ≤ openCost w+1 by omega)
    (show 0 ≤ (f.unit:Int) by omega)
  rw [Payment.permSum _ perm,Payment.cons,Cuts.charge,Int.mul_add,Int.mul_add,Int.mul_add] at total
  unfold Payment.newValue
  rw [←least]
  omega
end Seven.PositiveBridge.High.One

namespace Seven.PositiveBridge.High
def approved (f : WholeGate.Code) : Bool :=
  if f.mixed then f.payable && f.excess == 0 && One.checked f else payable f

theorem approvedPay (f : WholeGate.Code) (ok : approved f) (fixed : f.fixed a) :
    Paid (Dense.price f.p) a f.unit f.cap f.score := by
  unfold approved at ok
  split at ok
  · simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact One.paid f ok.1.1 ok.1.2 ok.2 fixed
  · exact paid f ok fixed
end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge
open Prefix Dense ClassTree

theorem Closed.valid (cl : Closed j rs) (s : simple cls j) : Valid rs := by
  obtain ⟨rot,x,route⟩ := cl
  refine ⟨?_,?_,(rot.perm.map cls).nodup_iff.mpr s⟩
  · intro a m
    obtain ⟨l,u,eq⟩ := List.append_of_mem m
    rw [eq] at route
    obtain ⟨_,_,r⟩ := (Micro.route_append _ _ _ _).mp route
    exact r.2.1
  · intro l r t z eq
    rw [eq] at route
    obtain ⟨_,_,step⟩ := (Micro.route_append _ _ _ _).mp route
    obtain ⟨_,d,_,link⟩ := step.2.2
    rw [link.1] at d
    exact d

theorem High.Paid.segment (q : Config) (lim : q.cost ≤ 137) (perm : q.ws.Perm (j::rest))
    (cert : High.Paid p u U M A) (sub : ∀ k, hits cls u k → hits cls (states a) k)
    (cl : Closed j (a++b)) (cost : cycleCost j = (a++b).length+1) :
    U*((a.length:Int)+1) + Payment.full p + A ≤
      137*U + M + (if b=[] then 0 else M) + Payment.value p (states a) := by
  classical
  have cover : ((states a ++ states b).map cls).Perm (j.map cls) := by
    simpa [states] using cl.1.perm.map cls
  have bill := cert.pressure q lim perm (by
    intro k hk
    apply cover.mem_iff.mp
    rw [List.map_append]
    exact List.mem_append_left _ (sub _ hk))
  have t : Payment.value p j = Payment.value p (states a ++ states b) :=
    Payment.permSum _ cover.symm
  rw [t,Payment.valueAppend,cost,List.length_append,Int.natCast_add,Int.mul_add,Int.mul_add] at bill
  rw [Int.mul_add]
  by_cases empty : b=[]
  · simp only [empty,↓reduceIte,states,List.flatMap_nil,Payment.value,List.map_nil,Payment.nil,
      List.length_nil,Int.natCast_zero,Int.mul_zero] at bill ⊢
    omega
  rw [ite_eq_right empty]
  have v := cl.valid (Micro.treeCycles q.tree _ (perm.mem_iff.mpr (.head _))).1
  have alone : atMostOne cls u (states b) := by
    intro x y ux bx _ _
    obtain ⟨i,hi,e⟩ := List.mem_map.mp (sub _ ux)
    obtain ⟨z,hz,f⟩ := List.mem_map.mp bx
    exact (Ends.distinctParts v i hi z hz (e.trans f.symm)).elim
  have bound := cert.normal.2.1 _ (BridgePrice.validGood v.parts.2 empty) alone
  rw [v.parts.2.cost empty] at bound
  omega

namespace High

def owed (f : WholeGate.Code) (xs : Path) (complete : Bool) : Int :=
  (f.unit:Int)*(xs.length+1) + f.total + f.score - 137*(f.unit:Int) -
    f.cap - (if complete then 0 else (f.cap:Int))

def fits (f : WholeGate.Code) (xs : Path) : Bool :=
  (f.mask &&& (Lead.mark xs).mask) == f.mask

def pressure (f : WholeGate.Code) (xs : Path) (complete : Bool) : Bool :=
  !fits f xs || decide (owed f xs complete ≤ (Fast.payments f.ordinary xs : Int))

private theorem subset (f : WholeGate.Code) (ok : fits f (Lead.ids rs)) (v : Valid rs) :
    ∀ i, f.mask.testBit (Index.cId i) = true → hits cls (states rs) i := by
  intro i h
  have both := congrArg (fun k : Nat=>k.testBit (Index.cId i)) (of_decide_eq_true ok)
  rw [Nat.testBit_and,h,Bool.true_and] at both
  obtain ⟨c,hc,eq⟩ := (Lead.mask_rows rs v.sizes _).mp both
  exact Index.cId_inj eq ▸ hc

theorem fits_pressure (q : Config) (lim : q.cost ≤ 137) (perm : q.ws.Perm (j::rest))
    (cl : Closed j (a++b)) (cost : cycleCost j = (a++b).length+1)
    (f : WholeGate.Code) (ok : approved f) (P : Rename.Perm) :
    pressure f (Lead.ids (a.map (Rename.row P))) b.isEmpty = true := by
  let ns := a.map (Rename.row P)
  let xs := Lead.ids ns
  change pressure f xs _ = true
  by_cases matchSet : fits f xs
  case neg => simp [pressure,matchSet]
  have valid := cl.valid (Micro.treeCycles q.tree _ (perm.mem_iff.mpr (.head _))).1
  have v : Valid ns := Rename.valid_map P _ valid.parts.1
  let keep := fun w : V => f.mask.testBit (Index.cId (cls (Rename.state P w)))
  let u := (states a).filter keep
  have fixed : f.fixed (u.map (Rename.state P)) := by
    intro i
    constructor
    · intro m
      have m' := subset f matchSet v i m
      rw [show states ns = (states a).map (Rename.state P) from Rename.states_map P _] at m'
      obtain ⟨w,hw,eq⟩ := List.mem_map.mp m'
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr
        ⟨x,List.mem_filter.mpr ⟨hx,by unfold keep;rw [eq];exact m⟩,rfl⟩,eq⟩
    · intro m
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      exact (List.mem_filter.mp hx).2
  have sub (i : K) (h : hits cls u i) : hits cls (states a) i := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨w,(List.mem_filter.mp hw).1,rfl⟩
  have cert := (approvedPay f ok fixed).pull P
  have bill := cert.segment q lim perm sub cl cost
  rw [Rename.full_map,f.full,Rename.value_map,←Rename.states_map] at bill
  have pay := Dense.paymentsF f.unit f.cap f.p ns v.sizes
  change (Fast.payments f.ordinary xs:Int) = Payment.value (price f.p) (states ns) at pay
  have size : xs.length = a.length := by simp [xs,Lead.ids,ns]
  simp only [pressure,matchSet,Bool.not_true,Bool.false_or,decide_eq_true_eq,owed,size,pay]
  dsimp only [ns]
  cases b <;> simp only [List.isEmpty,List.cons_ne_nil,↓reduceIte,Bool.false_eq_true] at *
  all_goals omega

end High
end Seven.PositiveBridge

end

section

namespace Seven.PositiveBridge.High
open Prefix ClassTree

def allowed (skip : Offer) (xs : Path) := ∀ a b, xs=a++b → b≠[] → skip a=false

theorem guided (walked : guide plain num den offer skip fuel v b used n m pre = true)
    (ok : allowed skip (pre.reverse++xs))
    (path : journey num den xs v b n m) (cap : xs.length ≤ fuel)
    (nd : xs.Pairwise (fun r t => claim r &&& claim t = 0))
    (avoid : ∀ t ∈ xs, used &&& claim t = 0) : offer (pre.reverse++xs) = true := by
  induction xs generalizing fuel v b used n m pre with
  | nil =>
    have paid : stop offer v b n m pre = true := by
      cases fuel with
      | zero => exact walked
      | succ _ => exact (Bool.and_eq_true_iff.mp walked).1
    simpa [stop,path.1,path.2.1,path.2.2.1,path.2.2.2] using paid
  | cons x xs ih =>
    obtain ⟨x,k⟩ := x
    obtain ⟨e,lo,hi,enter,mean,j,hj,leave,tail⟩ := path
    subst x
    cases fuel with
    | zero => simp at cap
    | succ fuel =>
      have bnd := ok _ _ rfl (by simp)
      have scanned := (Bool.and_eq_true_iff.mp walked).2
      simp only [bnd,Bool.false_or] at scanned
      have cut := List.all_eq_true.mp scanned
        (k-1) (List.mem_range.mpr (by omega))
      rw [show k-1+1=k by omega] at cut
      have a : ¬ ((k=6 ∧ !b) ∨ num*(n+1)>den*(m+k)) := by grind
      have d : used &&& reserved plain v k = 0 := avoid _ (.head _)
      simp only [process,ite_eq_right a,d,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at cut
      have next := Fast.all5_ok cut j hj
      have haveNext : ¬(k=6 ∧ !lock (plain.get v k).last j) := by grind
      simp only [ite_eq_right haveNext] at next
      have pair := List.pairwise_cons.mp nd
      have clear : ∀ t ∈ xs, (used ||| reserved plain v k) &&& claim t = 0 := by
        intro t mem
        change (used ||| claim (v,k)) &&& claim t = 0
        rw [Nat.and_or_distrib_right,avoid _ (.tail _ mem),pair.1 _ mem]
        rfl
      have done := ih next (by simpa [List.append_assoc] using ok) tail (by simpa using cap) pair.2 clear
      simpa [List.append_assoc] using done

@[simp] theorem pathLength (p : Rename.Perm) (xs : List Row) :
    (pathOf p xs).length = xs.length := by simp [pathOf,Lead.ids]

@[simp] theorem pathSize (p : Rename.Perm) (xs : List Row) :
    size (pathOf p xs) = (states xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.2 + size (pathOf p xs) = _
    simp [ih,visits]

theorem possibleOf (o : Opening j rs y) (P : Rename.Perm)
    (lo : 29 ≤ cycleCost j) (hi : 8*(Cuts.gain j+6)<3*(cycleCost j-1))
    (defi : Cuts.Early.deficit j ≤ 24) (s : Cuts.Early.slack j ≤ 72)
    (r : 35 ≤ 137-cycleCost j+Cuts.gain j) : possible (pathOf P rs) = true := by
  simp only [possible,pathLength,pathSize,o.mass,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_range]
  have c := o.cost
  unfold Cuts.Early.deficit Cuts.Early.slack Cuts.gain Cuts.mass at *
  refine ⟨by omega,?_⟩
  intro i h
  have pre := o.mean (rs.take i) (rs.drop i) (List.take_append_drop ..).symm
  have l : (rs.take i).length=i := by simp;omega
  have t : (pathOf P rs).take i = pathOf P (rs.take i) := by simp [pathOf,Lead.ids]
  rw [l,Int.mul_comm,←Int.natCast_mul,←Int.natCast_mul] at pre
  rw [t,pathSize]
  omega

end Seven.PositiveBridge.High

end

section

namespace Seven.PositiveBridge.High
open Prefix ClassTree

abbrev Pick := Path → Bool → List WholeGate.Code

def blocked (select : Pick) (closed : Bool) (xs : Path) : Bool :=
  (select xs closed).any (fun f => !pressure f xs closed && approved f)

def finalTest (select : Pick) (xs : Path) : Bool :=
  !possible xs || blocked select true xs

def checkDense (select : Pick) : Bool :=
  guide (Sole.stored plain) 5251 1000 (finalTest select) (blocked select false)
    135 0 true 0 0 0 []

theorem unblocked (q : Config) (lim : q.cost ≤ 137) (perm : q.ws.Perm (j::rest))
    (cl : Closed j (a++b)) (cost : cycleCost j = (a++b).length+1) (P : Rename.Perm) :
    blocked select b.isEmpty (pathOf P a) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨f,_,fail⟩ := List.any_eq_true.mp yes
  obtain ⟨no,ok⟩ := Bool.and_eq_true_iff.mp fail
  have hit := fits_pressure q lim perm cl cost f ok P
  rw [hit] at no
  contradiction

theorem checkedResidual (ok : checkDense select = true)
    (h : Candidate q) (mem : j ∈ q.ws) (pos : 0 < Cuts.gain j)
    (lo : 29 ≤ cycleCost j) (top : cycleCost j ≤ 136)
    (hi : 8*(Cuts.gain j+6)<3*(cycleCost j-1))
    (defi : Cuts.Early.deficit j ≤ 24) (s : Cuts.Early.slack j ≤ 72)
    (r : 35 ≤ 137-cycleCost j+Cuts.gain j) (o : Opening j rs y) : False := by
  obtain ⟨mn,third,lim,_⟩ := h
  have upper : q.cost ≤ 137 := by omega
  obtain ⟨a,b,eq⟩ := List.append_of_mem mem
  have cycle := o.cost
  have g := pos
  unfold Cuts.gain Cuts.mass at g
  have choose : Chosen q j (a++b) :=
    ⟨mn,third,by rw [eq];exact List.perm_middle,by omega,by omega⟩
  let P := Rename.normalize y
  have poss := possibleOf o P lo hi defi s r
  unfold Cuts.Early.deficit Cuts.gain Cuts.mass at defi
  obtain ⟨way,nd⟩ := ground 5251 1000 (by decide) o choose (by omega) (by omega) (by omega)
  have cl : Closed j rs := ⟨o.turn,y,o.route⟩
  have stable : allowed (blocked select false) (pathOf P rs) := by
    intro l t e ne
    have e' := e
    simp only [pathOf,Lead.ids,List.map_map] at e'
    obtain ⟨p,u,split,left,right⟩ := List.map_eq_append_iff.mp e'
    have notEmpty : u.isEmpty = false := by
      cases u with
      | nil => simp at right;contradiction
      | cons _ _ => rfl
    rw [split] at cycle cl
    have test := unblocked (select:=select) q upper choose.perm cl cycle P
    simpa only [pathOf,Lead.ids,List.map_map,left,notEmpty] using test
  have final := unblocked (select:=select) q upper choose.perm (a:=rs) (b:=[])
    (by simpa) (by simpa) P
  rw [checkDense,Sole.stored_eq] at ok
  have count : (pathOf P rs).length ≤ 135 := by rw [pathLength];omega
  have stop := guided ok stable way count nd (by simp)
  change finalTest select (pathOf P rs) = true at stop
  change blocked select true (pathOf P rs) = false at final
  simp [finalTest,poss,final] at stop
end Seven.PositiveBridge.High

end

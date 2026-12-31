import FourthTarget
import BandSound
import SixPoint
import SixCap
import BandBound
import LargeLift
import FourthCover

section

namespace Seven.Cost137.Fourth
open ClassTree Reflection WholeGate
def Spending (p : K → Nat) (a : List V) (U fee mn d : Int) :=
  ∀ w, atMostOne cls a w → simple cls w → 2 ≤ w.length → Cuts.light w 2 →
    mn ≤ cycleCost w → cycleCost w ≤ 54 → d ≤ Micro.loss w → Payment.newValue p w ≤ U*(cycleCost w-1)+fee

open LowLoss
open Dense (price)

theorem charged (c : Code) (fee : Nat) (fixed : c.fixed a) (pay : c.payable=true)
    (run : bound c fee = true) (m d : Int)
    (types : (14 ≤ m ∧ 0 ≤ d) ∨ (3 ≤ m ∧ 5 ≤ d)) :
    Spending (price c.p) a c.unit fee m d := by
  intro w one sp sz light lo hi loss
  let rise := fee/53
  let v := raised c rise
  change Band.checkUpTo v 53 (region fee rise) = true at run
  have same : v.p = c.p := rfl
  have unit : (v.unit:Int) = (c.unit:Int)+rise := by change ((c.unit+rise:Nat):Int)=_;omega
  have bounded : (rise:Int)*(cycleCost w-1) ≤ fee := by
    have b := Int.mul_le_mul_of_nonneg_left (show cycleCost w-1 ≤ 53 by omega)
      (show 0 ≤ (rise:Int) by omega)
    have : (rise:Int)*53 ≤ fee := by unfold rise;omega
    omega
  have zero : ∀ i, price v.p i = 0 → hits cls a i := by
    rw [same]
    exact Band.zeroHits c pay fixed
  unfold Payment.newValue
  by_cases hot : 0 ≤ Payment.value (price v.p) w - (v.unit:Int)*(cycleCost w-1)
  · have b := Band.checkUpTo_core v zero run sp sz light one (by omega) (by omega) hot
    unfold region at b
    have z := of_decide_eq_true b
    have cast : ((rise*((cycleCost w).toNat-1):Nat):Int) = (rise:Int)*(cycleCost w-1) := by
      rw [Int.natCast_mul,show (((cycleCost w).toNat-1:Nat):Int)=cycleCost w-1 by omega]
    rw [same,unit,Int.add_mul] at z hot
    unfold Micro.loss at loss
    omega
  · rw [same,unit,Int.add_mul] at hot
    omega

theorem Spending.rename (P : Rename.Perm) (h : Spending p (a.map (Rename.state P)) U fee mn d) :
    Spending (Rename.pull P p) a U fee mn d := by
  intro w one sp sz light lo hi loss
  have b := h _ (Rename.one_map P one) ((Rename.simple_map P w).mpr sp)
    (by simpa using sz) (Micro.lightMove P light) (by simpa using lo) (by simpa using hi) (by simpa [Micro.loss] using loss)
  simpa [Rename.newValue_map] using b

theorem Spending.replace (h : Spending p a U fee mn d) (eq : ∀ i, hits cls a i ↔ hits cls b i) :
    Spending p b U fee mn d := by
  intro w one
  exact h w (fun i j ai wi aj wj => one i j ((eq i).mp ai) wi ((eq j).mp aj) wj)

theorem Spending.reflect (h : Spending p (flip a) U fee mn d) :
    Spending (MovePrice.reflected p) a U fee mn d := by
  intro w one sp sz light lo hi loss
  have sym : symmetric Cuts.heavyEdge := by intro x y; simp [Cuts.heavyEdge,rev_delta]
  have ll : Cuts.light (flip w) 2 := by
    rw [Cuts.light_iff,tour_flip _ sym,←Cuts.light_iff]
    exact light
  have b := h _ (MovePrice.one_flip one) (rev_simple w sp) (by simpa using sz)
    ll (by simpa using lo) (by simpa using hi) (by simpa [Micro.loss] using loss)
  simpa [MovePrice.newValue_flip] using b

theorem Spending.back (x : V) (r : Bool) (h : Spending p (a.map (MovePrice.trans x r)) U fee mn d) :
    Spending (Rename.pull (Rename.normalize x).symm (if r then MovePrice.reflected p else p))
      a U fee mn d := by
  let P := (Rename.normalize x).symm
  cases r with
  | false => exact h.rename P
  | true =>
    have he : Spending p (flip (a.map (Rename.state P))) U fee mn d := by
      apply h.replace
      intro i
      simp [hits,Reflection.flip,List.map_map,Function.comp_def,MovePrice.trans,P]
    exact he.reflect.rename P
end Seven.Cost137.Fourth

end

section

namespace Seven.Cost137.Fourth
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
    ∃ p : Code, Six.alike c p = true ∧ p.payable=true ∧ fits p=true

def canCharge (w : List V) := 14 ≤ cycleCost w ∨ 3 ≤ cycleCost w ∧ 5 ≤ Micro.loss w

theorem exactReject (all : readyPrice)
    (a : Account q w ks s ell) (re : ks.Perm (fix++rest))
    (light : Cuts.light w 2) (big : canCharge w) (n : 4 ≤ ks.length)
    (z : Shape) (hit : z ∈ singles ++ pairs) (P : Rename.Perm)
    (mask : ∀ i, z.mask.testBit (Index.cId i) = true ↔
       hits cls (fix.flatten.map (Rename.state P)) i)
    (nr : (z.rows:Int) = total openCost fix) (nm : z.pieces = fix.length)
    (maxCost : s ≤ allowed z.pieces z.rows z.score) : False := by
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
  let room := room4 p (allowed p.pieces p.rows p.score)
  have bill (B : Int) (h : B < room)
      (credit : atMostOne cls fix.flatten w →
        Payment.newValue v w ≤ (p.unit:Int)*(cycleCost w-1)+B) : False := by
    apply paidReject a re test (by omega) (by omega) (by omega) credit
    rw [full,←nm,←nr,m,r]
    have fee := Int.mul_le_mul_of_nonneg_right maxCost (show 0≤(p.excess:Int) by omega)
    have k := Int.mul_nonneg (show 0≤(ks.length:Int)-4 by omega)
      (show 0≤(p.unit:Int)-p.cap by omega)
    rw [Int.mul_sub,Int.sub_mul,Int.sub_mul,Int.mul_comm (ks.length:Int) (p.unit:Int)] at k
    unfold room room4 at h
    simp only [Int.mul_sub,Int.mul_add,Int.sub_mul] at *
    omega
  obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree w a.mem
  simp only [fits,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at checked
  rcases checked with (neg | plain) | ⟨pos,scan⟩
  · have := a.restCost;omega
  · exact bill _ plain (closing sp sz (by have := a.cost;omega) test (by omega) (by omega))
  · change 0 < room at pos
    have bound : cycleCost w ≤ 54 := by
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

theorem notMedium (all : readyPrice)
    (a : Account q w ks s ell) (light : Cuts.light w 2)
    (sz : canCharge w) (n : 4 ≤ ks.length)
    (mem : u ∈ ks) (h : medium u) (maxCost : s ≤ allowed 1 (openCost u).toNat (score u).toNat) : False := by
  obtain ⟨P,z,hit,m,r,v,mask⟩ := Required.medium _ (a.cut.allGood u mem) h.1 h.2.1 h.2.2
  obtain ⟨l,t,eq⟩ := List.append_of_mem mem
  have re : ks.Perm ([u]++(l++t)) := by rw [eq];exact List.perm_middle
  exact exactReject all a re light sz n z (List.mem_append_left _ hit) P (by simpa using mask)
    (by simpa [total] using r) m (by rw [m,show z.rows=(openCost u).toNat by omega,show z.score=(score u).toNat by omega]; exact maxCost)

theorem isolated (all : readyPrice)
    (a : Account q w ks s ell) (light : Cuts.light w 2)
    (sz : canCharge w) (n : 4 ≤ ks.length) (maxCost : s ≤ 1) :
    ∀ u v rest, ks.Perm ([u,v]++rest) → tiny u → tiny v →
      openCost u = 16 → openCost v = 16 → False := by
  intro u v rest re tu tv ur vr
  have gu := a.cut.allGood u (re.mem_iff.mpr (by simp))
  have gv := a.cut.allGood v (re.mem_iff.mpr (by simp))
  have perm : q.p.Perm ((u++v)++rest.flatten) := by
    simpa [a.cut.flatten,List.append_assoc] using re.flatten
  have sp := (perm.map cls).nodup_iff.mp q.distinct
  rw [List.map_append] at sp
  obtain ⟨P,z,hit,m,r,_,mask⟩ := Required.pair _ _ gu gv (List.pairwise_append.mp sp).1 tu tv
  exact exactReject (fix:=[u,v]) (rest:=rest) all a re light sz n z
    (List.mem_append_right _ hit) P (by simpa using mask) (by simpa [total] using r) m
    (by rw [m,show z.rows=32 by omega];exact maxCost)
end Seven.Cost137.Fourth

end

section

namespace Seven.Cost137.Fourth
open ClassTree Cuts Cuts.Early Cuts.Early.LossTest Low HighLoss
set_option maxHeartbeats 3000000

private theorem peak (h : good u) (lo : 18 ≤ openCost u) (e : earning u ≤ 7) :
    score u ≤ 7 := by
  by_cases big : 20 ≤ openCost u
  · unfold score charge;omega
  obtain ⟨r,eq,z,b,_,_⟩ := cheapBounds _ h.1 h.2.1 h.2.2
  have t := b (by omega)
  have v : r=18 ∨ r=19 := by omega
  unfold score earning charge
  rcases v with rfl|rfl <;> simp [ShortHoles.bound] at t <;> omega

private theorem feeBounds (m : medium u) (x : 3 ≤ score u) :
    let B := allowed 1 (openCost u).toNat (score u).toNat
    3*score u-8 ≤ B ∧ (8 ≤ earning u → 2*score u+6 ≤ B ∧ 4*score u-8 ≤ B) := by
  have q : score u = 4*earning u-openCost u-1 := by unfold score charge;omega
  have := m.1
  simp only [allowed,Nat.reduceEqDiff,↓reduceIte]
  repeat' first | omega | split

private theorem threeTerms (xs : Strings) (n : xs.length=3) :
    ∃ x y z, xs=[x,y,z] := by
  cases xs with
  | nil => simp at n
  | cons x xs =>
    cases xs with
    | nil => simp at n
    | cons y xs =>
      cases xs with
      | nil => simp at n
      | cons z xs =>
        have : xs=[] := by simpa using n
        exact ⟨x,y,z,by simp [this]⟩

private theorem fourTerms (xs : Strings) (n : xs.length=4) :
    ∃ a b c d, xs=[a,b,c,d] := by
  cases xs with
  | nil => simp at n
  | cons a xs =>
    obtain ⟨b,c,d,rfl⟩ := threeTerms xs (by simpa using n)
    exact ⟨a,b,c,d,rfl⟩

theorem four (all : readyPrice) (a : Account q w ks s l) (light : Cuts.light w 2)
    (k : ks.length = 4) (sz : canCharge w) (big : 26 ≤ cycleCost w+4*Micro.loss w)
    (nl : ∀ u ∈ ks, 29 ≤ openCost u → score u ≤ 0) : False := by
  have g : 30 ≤ total earning ks := by have := a.gains;have := a.loss;have := a.restLoss;omega
  have p : 8+s ≤ total score ks := by have := a.scores;have := a.restLoss;omega
  have s0 := a.restCost
  have kind (u : List V) (hit : u ∈ ks) (pos : 0 < score u) : tiny u ∨ medium u := by
    have h := nl u hit
    exact (HighLoss.holes (a.cut.allGood _ hit) (by omega)).1 pos
  have paid (u : List V) (hit : u ∈ ks) (m : medium u) (x : 3 ≤ score u) :
      3*score u-8 < s ∧ (8 ≤ earning u → 2*score u+6 < s ∧ 4*score u-8 < s) := by
    have h := feeBounds m x
    by_cases cap : s ≤ allowed 1 (openCost u).toNat (score u).toNat
    · exact (notMedium all a light sz (by omega) hit m cap).elim
    · omega
  by_cases lost : ∃ t ∈ ks, score t ≤ 0
  · obtain ⟨t,m,lo⟩ := lost
    obtain ⟨l,r,e⟩ := List.append_of_mem m
    have re : ks.Perm (t::(l++r)) := by rw [e];exact List.perm_middle
    obtain ⟨x,y,z,eq⟩ := threeTerms (l++r) (by have := re.length_eq;simp only [List.length_cons] at this;omega)
    rw [eq] at re
    have sum := Payment.permSum score re
    change total score ks = total score [t,x,y,z] at sum
    have h : 8+s ≤ score x + score y + score z := by rw [sum] at p;simp [total] at p;omega
    have mx := re.mem_iff.mpr (show x ∈ [t,x,y,z] by simp)
    have my := re.mem_iff.mpr (show y ∈ [t,x,y,z] by simp)
    have mz := re.mem_iff.mpr (show z ∈ [t,x,y,z] by simp)
    have bound (u : List V) (hit : u ∈ ks) :
        3*score u < 8+s ∨ tiny u ∧ openCost u=16 ∧ score u=3 := by
      by_cases hi : 3 ≤ score u
      · rcases kind u hit (by omega) with tu|med
        · right
          exact ⟨tu,by unfold tiny at tu;omega,by unfold tiny at tu;omega⟩
        · have := paid u hit med hi;left;omega
      · left;omega
    have bx := bound x mx
    have by' := bound y my
    have bz := bound z mz
    have low : s ≤ 1 := by
      clear g p sum
      omega
    have forbid (u v tail) (perm : [t,x,y,z].Perm (u::v::tail))
        (hu : u ∈ ks) (hv : v ∈ ks) : score u ≤ 2 ∨ score v ≤ 2 := by
      rcases bound u hu with left|⟨tu,ru,_⟩
      · omega
      rcases bound v hv with right|⟨tv,rv,_⟩
      · omega
      exact (isolated all a light sz (by omega) low u v tail (re.trans perm) tu tv ru rv).elim
    have xy := forbid x y [t,z] (by
      apply List.perm_iff_count.mpr; intro i; simp only [List.count_cons,List.count_nil];omega) mx my
    have xz := forbid x z [t,y] (by
      apply List.perm_iff_count.mpr; intro i; simp only [List.count_cons,List.count_nil];omega) mx mz
    have yz := forbid y z [t,x] (by
      apply List.perm_iff_count.mpr; intro i; simp only [List.count_cons,List.count_nil];omega) my mz
    clear g p sum
    omega
  have part (u : List V) (hit : u ∈ ks) :
      (earning u ≤ 7 ∧ score u ≤ 7) ∨
      (2*score u+6 < s ∧ 4*score u-8 < s ∧ 4*earning u ≤ score u+29) := by
    have pos : 0 < score u := by
      by_cases low : score u ≤ 0
      · exact (lost ⟨u,hit,low⟩).elim
      · omega
    have q : score u = 4*earning u-openCost u-1 := by unfold score charge;omega
    rcases kind u hit pos with tinyU|med
    · unfold tiny at tinyU;left;omega
    by_cases low : earning u ≤ 7
    · exact .inl ⟨low,peak (a.cut.allGood _ hit) med.1 low⟩
    have n := med.2.1
    have := paid u hit med (by omega)
    right;omega
  obtain ⟨j,x,y,z,e⟩ := fourTerms ks k
  have hj := part j (by simp [e])
  have hx := part x (by simp [e])
  have hy := part y (by simp [e])
  have hz := part z (by simp [e])
  simp [e,total] at g p
  clear a all light sz big nl paid kind k lost part
  by_cases h : 21 ≤ s <;> omega
end Seven.Cost137.Fourth

end

section

namespace Seven.Cost137.Fourth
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
end Seven.Cost137.Fourth

end

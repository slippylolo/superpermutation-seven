import FiveTarget
import BandSound
import SixPoint
import SixCap
import BandBound
import LargeLift

section

namespace Seven.Cost137.Fifth
open ClassTree Reflection WholeGate
def Spending (p : K → Nat) (a : List V) (U fee mn d : Int) :=
  ∀ w, atMostOne cls a w → simple cls w → 2 ≤ w.length → Cuts.light w 2 →
    mn ≤ cycleCost w → cycleCost w ≤ 48 → d ≤ Micro.loss w → Payment.newValue p w ≤ U*(cycleCost w-1)+fee

open LowLoss
open Dense (price)

theorem charged (c : Code) (fee : Nat) (fixed : c.fixed a) (pay : c.payable=true)
    (run : bound true c fee = true) (m d : Int)
    (types : (14 ≤ m ∧ 0 ≤ d) ∨ (3 ≤ m ∧ 5 ≤ d)) :
    Spending (price c.p) a c.unit fee m d := by
  intro w one sp sz light lo hi loss
  let rise := fee/47
  let v := raised c rise
  change Band.checkUpTo v 47 (region true fee rise) = true at run
  have same : v.p = c.p := rfl
  have unit : (v.unit:Int) = (c.unit:Int)+rise := by change ((c.unit+rise:Nat):Int)=_;omega
  have bounded : (rise:Int)*(cycleCost w-1) ≤ fee := by
    have b := Int.mul_le_mul_of_nonneg_left (show cycleCost w-1 ≤ 47 by omega)
      (show 0 ≤ (rise:Int) by omega)
    have : (rise:Int)*47 ≤ fee := by unfold rise;omega
    omega
  have zero : ∀ i, price v.p i = 0 → hits cls a i := by
    rw [same]
    exact Band.zeroHits c pay fixed
  unfold Payment.newValue
  by_cases hot : 0 ≤ Payment.value (price v.p) w - (v.unit:Int)*(cycleCost w-1)
  · have b := Band.checkUpTo_core v zero run sp sz light one (by omega) (by omega) hot
    simp only [region,Bool.true_eq_false,false_and,false_or] at b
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
end Seven.Cost137.Fifth

end

section

namespace Seven.Cost137.Fifth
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
    ∃ p : Code, Six.alike c p = true ∧ p.payable=true ∧ fits true p=true

def canCharge (w : List V) := 14 ≤ cycleCost w ∨ 3 ≤ cycleCost w ∧ 5 ≤ Micro.loss w

theorem exactReject (all : readyPrice)
    (a : Account q w ks s ell) (re : ks.Perm (fix++rest))
    (light : Cuts.light w 2) (big : canCharge w) (n : 5 ≤ ks.length)
    (z : Shape) (hit : z ∈ singles ++ pairs) (P : Rename.Perm)
    (mask : ∀ i, z.mask.testBit (Index.cId i) = true ↔
       hits cls (fix.flatten.map (Rename.state P)) i)
    (nr : (z.rows:Int) = total openCost fix) (nm : z.pieces = fix.length)
    (maxCost : s ≤ allowed true z.pieces z.score) : False := by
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
  let room := room5 p (allowed true p.pieces p.score)
  have bill (B : Int) (h : B < room)
      (credit : atMostOne cls fix.flatten w →
        Payment.newValue v w ≤ (p.unit:Int)*(cycleCost w-1)+B) : False := by
    apply paidReject a re test (by omega) (by omega) (by omega) credit
    rw [full,←nm,←nr,m,r]
    have fee := Int.mul_le_mul_of_nonneg_right maxCost (show 0≤(p.excess:Int) by omega)
    have k := Int.mul_nonneg (show 0≤(ks.length:Int)-5 by omega)
      (show 0≤(p.unit:Int)-p.cap by omega)
    rw [Int.mul_sub,Int.sub_mul,Int.sub_mul,Int.mul_comm (ks.length:Int) (p.unit:Int)] at k
    unfold room room5 at h
    simp only [Int.mul_sub,Int.mul_add,Int.sub_mul] at *
    omega
  obtain ⟨sp,sz⟩ := Payment.cycleInfo _ _ q.tree w a.mem
  simp only [fits,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at checked
  rcases checked with (neg | plain) | ⟨pos,scan⟩
  · have := a.restCost;omega
  · exact bill _ plain (closing sp sz (by have := a.cost;omega) test (by omega) (by omega))
  · change 0 < room at pos
    have bound : cycleCost w ≤ 48 := by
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
    (sz : canCharge w) (n : 5 ≤ ks.length)
    (mem : u ∈ ks) (h : medium u) (maxCost : s ≤ allowed true 1 (score u).toNat) : False := by
  obtain ⟨P,z,hit,m,r,v,mask⟩ := Required.medium _ (a.cut.allGood u mem) h.1 h.2.1 h.2.2
  obtain ⟨l,t,eq⟩ := List.append_of_mem mem
  have re : ks.Perm ([u]++(l++t)) := by rw [eq];exact List.perm_middle
  exact exactReject all a re light sz n z (List.mem_append_left _ hit) P (by simpa using mask)
    (by simpa [total] using r) m (by rw [m,show z.score=(score u).toNat by omega]; exact maxCost)

theorem isolated (all : readyPrice)
    (a : Account q w ks s ell) (light : Cuts.light w 2)
    (sz : canCharge w) (n : 5 ≤ ks.length) (maxCost : s ≤ 7) : separate ks := by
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
end Seven.Cost137.Fifth

end

section

namespace Seven.Cost137.Fifth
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

set_option maxHeartbeats 2000000

theorem point (g : good u) (v : score u ≤ 8) : 3*earning u ≤ charge u := by
  by_cases big : 24 ≤ openCost u
  · have c : charge u = openCost u+1 := rfl
    unfold score at v
    omega
  obtain ⟨r,eq,z,b,_,_⟩ := cheapBounds _ g.1 g.2.1 g.2.2
  have t := b (by omega)
  simp only [ShortHoles.bound] at t
  simp only [score,earning,charge,eq] at v ⊢
  repeat' split at t
  all_goals omega

theorem points (ks : Strings) (ok : ∀ u ∈ ks, good u ∧ score u ≤ 8) :
    3*total earning ks ≤ total charge ks := by
  induction ks with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ok x (.head _)
    have := point a b
    have := ih (fun y m => ok y (.tail _ m))
    simp only [total_cons]
    omega

theorem scoreLimit (ks : Strings) (ok : ∀ u ∈ ks, score u ≤ t) :
    total score ks ≤ t*(ks.length:Int) := by
  induction ks with
  | nil => simp [total]
  | cons x xs ih =>
    have := ok x (.head _)
    have := ih (fun y m => ok y (.tail _ m))
    simp only [total_cons,List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
    omega

theorem five (all : readyPrice) (a : Account q w ks s l)
    (light : Cuts.light w 2) (k : ks.length = 5) (sz : canCharge w)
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
  have high (t : Int) (tt : 1 ≤ t)
      (full : ∀ y : Nat, t < (y:Int) → s ≤ allowed true 1 y)
      (u : List V) (m : u ∈ ks) (v : t < score u) : tiny u := by
    rcases Six.classify (a.cut.allGood u m) (nl u m) (by omega) with hit|med
    · exact hit
    exact (notMedium all a light sz (by omega) m med (full _ (by omega))).elim
  have upper (t : Int) (tt : 3 ≤ t)
      (full : ∀ y : Nat, t < (y:Int) → s ≤ allowed true 1 y)
      (u : List V) (m : u ∈ ks) : score u ≤ t := by
    by_cases hit : t < score u
    · have h := high t (by omega) full u m hit
      unfold tiny at h
      omega
    · omega
  have b31 : s ≤ 31 := by omega
  have top := upper 8 (by omega) (by intro y o; simp only [allowed,↓reduceIte];repeat' first | omega | split)
  have h1 := points ks (fun u m => ⟨a.cut.allGood u m,top u m⟩)
  have b27 : s ≤ 27 := by omega
  have top := upper 6 (by omega) (by intro y o; simp only [allowed,↓reduceIte];repeat' first | omega | split)
  have h2 := Six.points ks (fun u m => ⟨a.cut.allGood u m,top u m⟩)
  have b17 : s ≤ 17 := by omega
  have h3 := scoreLimit ks (upper 4 (by omega) (by intro y o; simp only [allowed,↓reduceIte];repeat' first | omega | split))
  have b12 : s ≤ 12 := by omega
  have h4 := scoreLimit ks (upper 3 (by omega) (by intro y o; simp only [allowed,↓reduceIte];repeat' first | omega | split))
  have b7 : s ≤ 7 := by omega
  have ok := high 1 (by omega) (by intro y o; simp only [allowed,↓reduceIte];repeat' first | omega | split)
  have last := Six.scoreBound ok (isolated all a light sz (by omega) b7) (by omega)
  omega
end Seven.Cost137.Fifth

end

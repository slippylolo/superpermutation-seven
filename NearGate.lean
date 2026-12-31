import BandSound
import TriCheck
import FourGate
import SevenPlus.ABounds
namespace Seven.NearTri
open LowLoss Prefix Dense WholeGate Cuts.Early.Interval ClassTree Reflection

open LowTri (Cases allowed screenWith)
abbrev Applies := LowFour.Applies
def screen (c : Code) := ∃ pick, screenWith [] pick c = true
def bonus (p : K → Nat) (a : List V) (U M : Int) :=
  ∀ w, atMostOne cls a w → simple cls w → 2 ≤ w.length → Cuts.light w 2 →
    Applies w → 0 ≤ Micro.loss w → cycleCost w ≤ 56 →
    Payment.newValue p w ≤ U*(cycleCost w-1)+(U-M)

theorem standard (ok : Prices p a U M) (small : 2*M ≤ U) (one : atMostOne cls a w)
    (sp : simple cls w) (sz : 2 ≤ w.length) (lo : 2 ≤ cycleCost w) :
    Payment.newValue p w ≤ U*(cycleCost w-1)+(U-M) := by
  obtain ⟨ss,h⟩ := Cuts.cyclePartition w sp sz (by omega)
  have b := Payment.pieces p a w ss U M ok.limit ok.test.2.1 one h.nonempty h.perm h.allGood
  have c := h.cost
  change cycleCost w = Payment.sum Cuts.charge ss + _ + _ at c
  have : 0 ≤ Cuts.surcharge w := by unfold Cuts.surcharge;split <;> omega
  have upper := Int.mul_le_mul_of_nonneg_left (show Payment.sum Cuts.charge ss ≤ cycleCost w by omega)
    ok.scale
  unfold Payment.newValue
  rw [Int.mul_sub,Int.mul_one]
  omega

theorem screened (c : Code) (h : screenWith skip pick c = true) (fixed : c.fixed a)
    (pay : c.payable=true) (ok : Prices (price c.p) a c.unit c.cap) :
    ∀ w, atMostOne cls a w → simple cls w → 2 ≤ w.length → Cuts.light w 2 →
    Applies w → 0 ≤ Micro.loss w → cycleCost w ≤ 56 →
    ((cycleCost w).toNat,(Micro.loss w).toNat) ∉ skip →
    Payment.newValue (price c.p) w ≤ c.unit*(cycleCost w-1)+((c.unit:Int)-c.cap) := by
  intro w one sp sz light lo loss hi side
  unfold Applies LowFour.Applies at lo
  by_cases small : 2*c.cap ≤ c.unit
  · exact standard ok (by omega) one sp sz (by omega)
  simp only [screenWith,Bool.or_eq_true,decide_eq_true_eq,small,false_or] at h
  let fee := (c.unit-c.cap)
  let cut := min (fee/5) (pick c)
  let rise := (fee-5*cut)/55
  let v := LowFour.shifted c cut rise
  change Band.checkUpTo v 55 (allowed skip fee cut rise) = true at h
  have lim := ok.limit
  have f : (fee:Int)=((c.unit:Int)-c.cap) := by unfold fee;omega
  have d : 5*(cut:Int) ≤ fee := by unfold cut;omega
  have unit : (v.unit:Int) = (c.unit:Int)-5*cut+rise := by
    change (((c.unit-5*cut+rise):Nat):Int)=_
    omega
  have bounded : (rise:Int)*(cycleCost w-1)+5*cut ≤ fee := by
    have b := Int.mul_le_mul_of_nonneg_left (show cycleCost w-1 ≤ 55 by omega)
      (show 0 ≤ (rise:Int) by omega)
    have : (rise:Int)*55+5*cut ≤ fee := by unfold rise;omega
    omega
  have atPrice (i) : price v.p i = LowFour.trim cut (price c.p i) := LowFour.shiftedPrice c cut rise (Index.cId i)
  have zero : ∀ i, price v.p i = 0 → hits cls a i := by
    intro i e
    apply Band.zeroHits c pay fixed i
    rw [atPrice,LowFour.trim] at e
    split at e <;> omega
  have inc (i) : (price c.p i:Int) ≤ price v.p i + cut := by
    rw [atPrice,LowFour.trim];split <;> omega
  have omitted : Payment.newValue (price c.p) w ≤ Payment.value (price v.p) w + (cut:Int)*((w.length:Int)-1) := by
    cases w with
    | nil => simp at sz
    | cons x xs => simpa using LowFour.omitBound _ _ (cut:Int) inc x xs
  unfold Micro.loss at loss lo
  have cap := Int.mul_le_mul_of_nonneg_left (show (w.length:Int)-1 ≤ 5*cycleCost w by omega)
    (show 0 ≤ (cut:Int) by omega)
  have regroup : (5*(cut:Int))*(cycleCost w-1) = (cut:Int)*(5*cycleCost w) - 5*cut := by
    rw [Int.mul_sub,Int.mul_one,← Int.mul_assoc (cut:Int),Int.mul_comm (cut:Int) 5]
  by_cases hot : 0 ≤ Payment.value (price v.p) w - (v.unit:Int)*(cycleCost w-1)
  · have b := Band.checkUpTo_core v zero h sp sz light one (by omega) (by omega) hot
    have eq : 5*(cycleCost w).toNat+1-w.length = (Micro.loss w).toNat := by unfold Micro.loss;omega
    have clear : skip.contains ((cycleCost w).toNat, (Micro.loss w).toNat) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes; exact side (List.contains_iff_mem.mp yes)
    simp only [allowed,eq,clear,Bool.or_false,LowFour.allowed] at b
    have z := of_decide_eq_true b
    have cn : (((cycleCost w).toNat-1:Nat):Int) = cycleCost w-1 := by omega
    have cast : ((rise*((cycleCost w).toNat-1):Nat):Int) = (rise:Int)*(cycleCost w-1) := by
      rw [Int.natCast_mul,cn]
    have size : ((cut*w.length:Nat):Int) = (cut:Int)*w.length := by rw [Int.natCast_mul]
    have rest : ((cut*(5*((cycleCost w).toNat-1)+1):Nat):Int) =
        (5*(cut:Int))*(cycleCost w-1)+cut := by
      rw [Int.natCast_mul,Int.natCast_add,Int.natCast_mul,cn]
      change (cut:Int)*(5*(cycleCost w-1)+1)=_
      rw [Int.mul_add,Int.mul_one,←Int.mul_assoc,Int.mul_comm (cut:Int) 5]
    rw [unit,Int.add_mul,Int.sub_mul] at z hot
    rw [Int.mul_sub,Int.mul_one] at omitted
    omega
  · rw [unit,Int.add_mul,Int.sub_mul,regroup] at hot
    omega

theorem ofScreen (c : Code) (h : screen c) (fixed : c.fixed a)
    (pay : c.payable=true) (ok : Prices (price c.p) a c.unit c.cap) :
    bonus (price c.p) a c.unit c.cap := by
  obtain ⟨_,h⟩ := h
  intro w one sp sz light lo loss hi
  exact screened c h fixed pay ok w one sp sz light lo loss hi (by simp)

theorem bonusRename (P : Rename.Perm) (h : bonus p (a.map (Rename.state P)) U M) :
    bonus (Rename.pull P p) a U M := by
  intro w one sp sz light lo loss hi
  have b := h _ (Rename.one_map P one) ((Rename.simple_map P w).mpr sp)
    (by simpa using sz) (Micro.lightMove P light) (by simpa [Applies,LowFour.Applies,Micro.loss] using lo)
    (by simpa [Micro.loss] using loss) (by simpa using hi)
  simpa [Rename.newValue_map] using b

theorem reflect (h : bonus p (flip a) U M) : bonus (MovePrice.reflected p) a U M := by
  intro w one sp sz light lo loss hi
  have sym : symmetric Cuts.heavyEdge := by intro x y; simp [Cuts.heavyEdge,Reflection.rev_delta]
  have ll : Cuts.light (flip w) 2 := by
    rw [Cuts.light_iff,tour_flip _ sym,←Cuts.light_iff]
    exact light
  have b := h _ (MovePrice.one_flip one) (Reflection.rev_simple w sp) (by simpa using sz) ll
    (by simpa [Applies,LowFour.Applies,Micro.loss] using lo) (by simpa [Micro.loss] using loss) (by simpa using hi)
  simpa [MovePrice.newValue_flip] using b

structure Qual (w : List V) : Prop where
  sp : simple cls w
  size : 2 ≤ w.length
  light : Cuts.light w 2
  applies : Applies w
  loss : 0 ≤ Micro.loss w
  hi : cycleCost w ≤ 56

theorem Qual.move (h : Qual w) (P : Rename.Perm) : Qual (w.map (Rename.state P)) := by
  refine ⟨(Rename.simple_map P w).mpr h.sp,by simpa using h.size,Micro.lightMove P h.light,?_,?_,?_⟩
  · simpa [Applies,LowFour.Applies,Micro.loss] using h.applies
  · simpa [Micro.loss] using h.loss
  · simpa using h.hi

theorem Qual.rev (h : Qual w) : Qual (flip w) := by
  have sym : symmetric Cuts.heavyEdge := by intro x y; simp [Cuts.heavyEdge,Reflection.rev_delta]
  refine ⟨Reflection.rev_simple w h.sp,by simpa using h.size,?_,?_,?_,?_⟩
  · rw [Cuts.light_iff,tour_flip _ sym,←Cuts.light_iff]
    exact h.light
  · simpa [Applies,LowFour.Applies,Micro.loss] using h.applies
  · simpa [Micro.loss] using h.loss
  · simpa using h.hi

def credit (p : K → Nat) (U M t : Int) (w : List V) :=
  Payment.newValue p w ≤ U*(cycleCost w-1)+(U-M)+t

def hand (w : List V) (b a e : List Row) :=
  ∃ p U M t, Prices p (states a) U M ∧ credit p U M t w ∧
    Cuts.Early.Interval.surplus p U b + Cuts.Early.Interval.surplus p U e + t < target p U M 2 a.length
end Seven.NearTri

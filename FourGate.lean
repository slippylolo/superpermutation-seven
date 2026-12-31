import BandSound
import FourCheck
import SevenPlus.ABounds
namespace Seven.LowFour
open LowLoss Prefix Dense WholeGate Cuts.Early.Interval ClassTree Reflection

def Applies (w : List V) :=
  14 ≤ cycleCost w ∨ (4 ≤ cycleCost w ∧ 5 ≤ Micro.loss w)

def bonus (p : K → Nat) (a : List V) (U M : Int) :=
  ∀ w, atMostOne cls a w → simple cls w → 2 ≤ w.length → Cuts.light w 2 →
    Applies w → 0 ≤ Micro.loss w → cycleCost w ≤ 52 →
    Payment.newValue p w ≤ U*(cycleCost w-1)+2*(U-M)

theorem standard (ok : Prices p a U M) (small : 3*M ≤ 2*U) (one : atMostOne cls a w)
    (sp : simple cls w) (sz : 2 ≤ w.length) (lo : 2 ≤ cycleCost w) :
    Payment.newValue p w ≤ U*(cycleCost w-1)+2*(U-M) := by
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

theorem basic (ok : Prices p a U M) (small : 3*M ≤ 2*U) : bonus p a U M := by
  intro w one sp sz _ lo _ _
  exact standard ok small one sp sz (by unfold Applies at lo;omega)

theorem bump (p t : K → Nat) (D : Int) (h : ∀ i, (p i:Int) ≤ t i + D)
    (xs : List V) : Payment.value p xs ≤ Payment.value t xs + D*xs.length := by
  unfold Payment.value
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h (cls x)
    simp only [List.map_cons,Payment.cons,Payment.weight,List.length_cons,Int.natCast_add,
      Int.mul_add,Int.natCast_one,Int.mul_one]
    omega

theorem omitBound (p t : K → Nat) (D : Int) (h : ∀ i, (p i:Int) ≤ t i + D)
    (x : V) (xs : List V) :
    Payment.newValue p (x::xs) ≤ Payment.value t (x::xs) + D*xs.length := by
  induction xs generalizing x with
  | nil => simp [Payment.newValue,Payment.value,Payment.weight,Payment.least]
  | cons y ys ih =>
    have tail := ih y
    have plain := bump p t D h (y::ys)
    have price := h (cls x)
    simp only [Payment.newValue,Payment.value,List.map_cons,Payment.cons,
      Payment.weight,List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one] at *
    rw [Payment.least]
    omega

theorem shiftedPrice (c : Code) (d r i : Nat) : (shifted c d r).p i = trim d (c.p i) := by
  simp only [Code.p,shifted,Array.getElem?_map]
  cases c.numbers[i]? <;> simp [trim]

theorem ofScreen (c : Code) (h : screen c) (fixed : c.fixed a)
    (pay : c.payable=true) (ok : Prices (price c.p) a c.unit c.cap) :
    bonus (price c.p) a c.unit c.cap := by
  by_cases small : 3*c.cap ≤ 2*c.unit
  · exact basic ok (by omega)
  simp only [screen,Bool.or_eq_true,decide_eq_true_eq,small,false_or] at h
  intro w one sp sz light lo loss hi
  unfold Applies at lo
  let fee := 2*(c.unit-c.cap)
  let cut := min (fee/5) (choice c)
  let rise := (fee-5*cut)/51
  let v := shifted c cut rise
  change Band.checkUpTo v 51 (allowed fee cut rise) = true at h
  have lim := ok.limit
  have f : (fee:Int)=2*((c.unit:Int)-c.cap) := by unfold fee;omega
  have d : 5*(cut:Int) ≤ fee := by unfold cut;omega
  have unit : (v.unit:Int) = (c.unit:Int)-5*cut+rise := by
    change (((c.unit-5*cut+rise):Nat):Int)=_
    omega
  have bounded : (rise:Int)*(cycleCost w-1)+5*cut ≤ fee := by
    have b := Int.mul_le_mul_of_nonneg_left (show cycleCost w-1 ≤ 51 by omega)
      (show 0 ≤ (rise:Int) by omega)
    have : (rise:Int)*51+5*cut ≤ fee := by unfold rise;omega
    omega
  have atPrice (i) : price v.p i = trim cut (price c.p i) := shiftedPrice c cut rise (Index.cId i)
  have zero : ∀ i, price v.p i = 0 → hits cls a i := by
    intro i e
    apply Band.zeroHits c pay fixed i
    rw [atPrice,trim] at e
    split at e <;> omega
  have inc (i) : (price c.p i:Int) ≤ price v.p i + cut := by
    rw [atPrice,trim];split <;> omega
  have omitted : Payment.newValue (price c.p) w ≤ Payment.value (price v.p) w + (cut:Int)*((w.length:Int)-1) := by
    cases w with
    | nil => simp at sz
    | cons x xs => simpa using omitBound _ _ (cut:Int) inc x xs
  unfold Micro.loss at loss lo
  have cap := Int.mul_le_mul_of_nonneg_left (show (w.length:Int)-1 ≤ 5*cycleCost w by omega)
    (show 0 ≤ (cut:Int) by omega)
  have regroup : (5*(cut:Int))*(cycleCost w-1) = (cut:Int)*(5*cycleCost w) - 5*cut := by
    rw [Int.mul_sub,Int.mul_one,← Int.mul_assoc (cut:Int),Int.mul_comm (cut:Int) 5]
  by_cases hot : 0 ≤ Payment.value (price v.p) w - (v.unit:Int)*(cycleCost w-1)
  · have b := Band.checkUpTo_core v zero h sp sz light one (by omega) (by omega) hot
    unfold allowed at b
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

theorem bonusRename (P : Rename.Perm) (h : bonus p (a.map (Rename.state P)) U M) :
    bonus (Rename.pull P p) a U M := by
  intro w one sp sz light lo loss hi
  have b := h _ (Rename.one_map P one) ((Rename.simple_map P w).mpr sp)
    (by simpa using sz) (Micro.lightMove P light) (by simpa [Applies,Micro.loss] using lo)
    (by simpa [Micro.loss] using loss) (by simpa using hi)
  simpa [Rename.newValue_map] using b

theorem reflect (h : bonus p (flip a) U M) : bonus (MovePrice.reflected p) a U M := by
  intro w one sp sz light lo loss hi
  have sym : symmetric Cuts.heavyEdge := by intro x y; simp [Cuts.heavyEdge,Reflection.rev_delta]
  have ll : Cuts.light (flip w) 2 := by
    rw [Cuts.light_iff,tour_flip _ sym,←Cuts.light_iff]
    exact light
  have b := h _ (MovePrice.one_flip one) (Reflection.rev_simple w sp) (by simpa using sz) ll
    (by simpa [Applies,Micro.loss] using lo) (by simpa [Micro.loss] using loss) (by simpa using hi)
  simpa [MovePrice.newValue_flip] using b

theorem bonusFlip (h : bonus p a U M) : bonus (MovePrice.reflected p) (flip a) U M := by
  apply reflect
  intro w one
  exact h w (fun i j ai wi aj wj => one i j (by simpa [hit_flip] using ai) wi
    (by simpa [hit_flip] using aj) wj)

end Seven.LowFour

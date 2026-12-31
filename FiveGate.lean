import BandSound
import FiveCheck
import SevenPlus.ABounds
namespace Seven.LowFive
open LowLoss Prefix Dense WholeGate Cuts.Early.Interval ClassTree Reflection

def Applies (w : List V) :=
  7 ≤ cycleCost w ∨ (3 ≤ cycleCost w ∧ 5 ≤ Micro.loss w)

def bonus (p : K → Nat) (a : List V) (U M : Int) :=
  ∀ w, atMostOne cls a w → simple cls w → 2 ≤ w.length → Cuts.light w 2 →
    Applies w → 0 ≤ Micro.loss w → cycleCost w ≤ 48 →
    Payment.newValue p w ≤ U*(cycleCost w-1)+3*(U-M)

theorem basic (ok : Prices p a U M) (small : 4*M ≤ 3*U) : bonus p a U M := by
  intro w one sp sz _ lo _ _
  unfold Applies at lo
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

theorem ofScreen (c : Code) (h : screen c) (fixed : c.fixed a)
    (pay : c.payable=true) (ok : Prices (price c.p) a c.unit c.cap) :
    bonus (price c.p) a c.unit c.cap := by
  simp only [screen,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with small | run
  · exact basic ok (by omega)
  intro w one sp sz light lo loss hi
  unfold Applies at lo
  let fee := 3*(c.unit-c.cap)
  let rise := fee/47
  let v := raised c rise
  change Band.checkUpTo v 47 (allowed fee rise) = true at run
  have same : v.p = c.p := rfl
  have unit : (v.unit:Int) = (c.unit:Int)+rise := by change ((c.unit+rise:Nat):Int)=_;rw [Int.natCast_add]
  have lim := ok.limit
  have f : (fee:Int)=3*((c.unit:Int)-c.cap) := by unfold fee;omega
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
    unfold allowed at b
    have z := of_decide_eq_true b
    have cast : ((rise*((cycleCost w).toNat-1):Nat):Int) = (rise:Int)*(cycleCost w-1) := by
      rw [Int.natCast_mul,show (((cycleCost w).toNat-1:Nat):Int)=cycleCost w-1 by omega]
    rw [same,unit,Int.add_mul] at z hot
    unfold Micro.loss at loss lo
    omega
  · rw [same,unit,Int.add_mul] at hot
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

def strongArms (k : Nat) (b a e : List Row) :=
  ∃ p U M, Prices p (states a) U M ∧ bonus p (states a) U M ∧
    Cuts.Early.Interval.surplus p U b + Cuts.Early.Interval.surplus p U e < target p U M k a.length
end Seven.LowFive

import FewTarget
import BandSound
namespace Seven.Cost137.Few
open ClassTree Reflection WholeGate
def Spending (p : K → Nat) (a : List V) (U fee mn d : Int) :=
  ∀ w, atMostOne cls a w → simple cls w → 2 ≤ w.length → Cuts.light w 2 →
    mn ≤ cycleCost w → cycleCost w ≤ 66 → d ≤ Micro.loss w → Payment.newValue p w ≤ U*(cycleCost w-1)+fee


open LowLoss
open Dense (price)

theorem charged (c : Code) (fee : Nat) (fixed : c.fixed a) (pay : c.payable=true)
    (run : bound c fee = true) (m d : Int)
    (types : (14 ≤ m ∧ 0 ≤ d) ∨ (3 ≤ m ∧ 5 ≤ d)) :
    Spending (price c.p) a c.unit fee m d := by
  intro w one sp sz light lo hi loss
  let rise := fee/65
  let v := raised c rise
  change Band.checkUpTo v 65 (region fee rise) = true at run
  have same : v.p = c.p := rfl
  have unit : (v.unit:Int) = (c.unit:Int)+rise := by change ((c.unit+rise:Nat):Int)=_;omega
  have bounded : (rise:Int)*(cycleCost w-1) ≤ fee := by
    have b := Int.mul_le_mul_of_nonneg_left (show cycleCost w-1 ≤ 65 by omega)
      (show 0 ≤ (rise:Int) by omega)
    have : (rise:Int)*65 ≤ fee := by unfold rise;omega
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
end Seven.Cost137.Few

import SparseGate
import SevenPlus.ZeroSound
import SevenPlus.SoleTest

namespace Seven.PositiveBridge.Toll
open Prefix ClassTree Dense

instance (c m : Int) : Decidable (profile c m) := by unfold profile; infer_instance

def rises (fee : Int) (n : Nat) (gain : Int) :=
  decide (fee*(n:Int) ≤ max (28*gain) (118*gain) ∧ min 0 fee ≤ gain)

theorem rises_ok {n : Nat} {r fee g : Int} (h : (n:Int)*fee ≤ r*g) (lo : 28 ≤ r) (hi : r ≤ 118) (cap : (n:Int) ≤ r)
    (pos : 0 ≤ (n:Int)) : rises fee n g = true := by
  unfold rises
  apply decide_eq_true
  rw [Int.mul_comm fee]
  constructor
  · by_cases hg : 0 ≤ g
    · have := Int.mul_le_mul_of_nonneg_right hi hg
      omega
    · have := Int.mul_le_mul_of_nonneg_right lo (show 0 ≤ -g by omega)
      rw [Int.mul_neg,Int.mul_neg] at this
      omega
  · apply Int.le_of_not_gt
    intro bad
    have := Int.mul_lt_mul_of_pos_left bad (show 0 < r by omega)
    have a := Int.mul_le_mul_of_nonneg_left (show min 0 fee ≤ fee by omega) pos
    have b := Int.mul_le_mul_of_nonneg_right cap (show 0 ≤ -(min 0 fee) by omega)
    rw [Int.mul_neg,Int.mul_neg] at b
    omega

abbrev State := Nat → Nat → Nat → Nat → Int → Int → Bool

def clear (W : Int) (first v n size : Nat) (pay : Int) :=
  v != first || decide (pay < W) || !decide (profile ((n:Int)+1) size)

def advance (t a : Fast.Table) (fee : Int) (next : State)
    (v used n size : Nat) (pay gain : Int) (k : Nat) : Bool :=
  let x := t.get v k
  let g := gain+(a.get v k).pay-t.unit
  !rises fee (n+1) g || !x.distinct || used &&& x.mask != 0 ||
    Fast.all5 (fun i => next (t.next x.last i) (used ||| x.mask)
      (n+1) (size+k) (pay+x.pay-t.unit) g)

def walk (t a : Fast.Table) (W fee : Int) (first : Nat) : Nat → State
  | 0,v,_,n,size,pay,_ => clear W first v n size pay
  | fuel+1,v,used,n,size,pay,gain => clear W first v n size pay &&
    (List.range 6).all (fun i => advance t a fee (walk t a W fee first fuel) v used n size pay gain (i+1))

theorem clear_ok {W fee : Int} (h : walk t a W fee first fuel v used n size pay gain = true) :
    clear W first v n size pay = true := by
  cases fuel with
  | zero => exact h
  | succ fuel => exact (Bool.and_eq_true_iff.mp h).1

theorem next_ok {W fee : Int} (h : walk t a W fee first (fuel+1) v used n size pay gain = true)
    (lo : 1 ≤ k) (hi : k ≤ 6) (good : (t.get v k).distinct = true)
    (fresh : used &&& (t.get v k).mask = 0)
    (up : rises fee (n+1) (gain+(a.get v k).pay-t.unit) = true) (hj : j < 5) :
    walk t a W fee first fuel (t.next (t.get v k).last j) (used ||| (t.get v k).mask)
      (n+1) (size+k) (pay+(t.get v k).pay-t.unit) (gain+(a.get v k).pay-t.unit) = true := by
  have z := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 (k-1) (List.mem_range.mpr (by omega))
  simp [show k-1+1=k by omega,advance,up,good,fresh] at z
  exact Fast.all5_ok z _ hj

def actual (u : Nat) (p : Nat → Nat) := fwd u 0 p

def tally (p : Nat → Nat) (u : Nat) (a : List Row) :=
  Payment.value (price p) (states a) - (u:Int)*a.length

theorem tallyMore (p : Nat → Nat) (u : Nat) (a : List Row) (s : sized r) :
    tally p u (a++[r]) = tally p u a + (Fast.info (actual u p) (liftRow r)).pay - u := by
  have val := (rowInfoF u 0 p r s).2.1
  have h := sumValue p (visits r)
  simp only [tally,states,List.flatMap_append,Payment.valueAppend,List.length_append,
    List.length_singleton,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,actual,val]
  omega

end Seven.PositiveBridge.Toll

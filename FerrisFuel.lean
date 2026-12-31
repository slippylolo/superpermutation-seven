import FerrisStep
import PressureWalk
namespace Seven.PositiveBridge.Ferris
open Prefix Dense WholeGate

theorem credit (r t : Nat) (w : Int) (f : Nat) (v : Int)
    (lo : 28 ≤ r) (hi : r ≤ 118) (le : t ≤ r) (up : (t:Int)*(w+f) ≤ (r:Int)*v) :
    0 ≤ v + (discount w f:Int)*(min t 28:Nat) := by
  have b := of_decide_eq_true (Toll.rises_ok up (by omega) (by omega) (by omega) (by omega))
  have g : -28*(discount w f:Int) ≤ w+f := by unfold discount;omega
  have nonneg := Int.mul_nonneg (show (0:Int) ≤ discount w f by omega)
    (show (0:Int) ≤ (min t 28:Nat) by omega)
  by_cases h : 0 ≤ v
  · omega
  by_cases small : t ≤ 28
  · rw [Nat.min_eq_left small]
    have e := Int.mul_le_mul_of_nonneg_right g (show 0 ≤ (t:Int) by omega)
    rw [Int.mul_assoc] at e
    omega
  · rw [Nat.min_eq_right (show 28 ≤ t by omega)]
    omega

def fuelOf (c : Code) (f d k : Nat) (rs : List Row) :=
  Toll.tally (rate c f d) k rs

def balance (a : Search) (c : Code) (f d : Nat) (pre : List Row) :=
  1 + fuelOf c f d a.unit pre + ((a.unit:Int)-a.early)*(min pre.length 28:Nat)

theorem moreBalance (a : Search) (c : Code) (f d : Nat) (pre : List Row) (sz : sized r) :
    balance a c f d (pre++[r]) = balance a c f d pre +
      (cost c f d (Index.vId r.1) r.2).pay - fare a pre.length := by
  unfold balance fuelOf
  rw [Toll.tallyMore _ _ _ sz,List.length_append,List.length_singleton]
  have e : (cost c f d (Index.vId r.1) r.2).pay =
      (Fast.info (Toll.actual a.unit (rate c f d)) (liftRow r)).pay := (bill ..).1
  rw [e]
  unfold fare
  split
  · rw [Nat.min_eq_left (show pre.length+1 ≤ 28 by omega),Nat.min_eq_left (show pre.length ≤ 28 by omega),
      Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
    omega
  · rw [Nat.min_eq_right (show 28 ≤ pre.length+1 by omega),Nat.min_eq_right (show 28 ≤ pre.length by omega)]
    omega
end Seven.PositiveBridge.Ferris

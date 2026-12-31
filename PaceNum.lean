import Pace

namespace Seven.Pace
open EndNames Tile Tight


theorem small_nat (n : Nat) : (small n).toNat = min 1000000 n := by
  simp only [small,Nat.toUInt32,UInt32.toNat_ofNat']
  omega

theorem plus (s y : Nat) (hs : s ≤ 100000) :
    (small s + small y).toNat = s + min 1000000 y := by
  rw [UInt32.toNat_add,small_nat,small_nat]
  omega

theorem below (s y u : Nat) (hs : s ≤ 100000) (hu : u ≤ 100000) :
    small s + small y ≤ small u ↔ s+y ≤ u := by
  rw [UInt32.le_iff_toNat_le,plus _ _ hs,small_nat]; omega

theorem debit (s y u m : Nat) (hs : s ≤ 100000) (hu : u ≤ 100000) (hm : m ≤ 100000)
    (lo : ¬small s + small y ≤ small u)
    (hi : small s + small y-small u ≤ small m) :
    s+y-u ≤ m ∧ small s+small y-small u = small (s+y-u) := by
  have le : small u ≤ small s + small y := by
    simp only [UInt32.le_iff_toNat_le] at lo ⊢
    omega
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ le,plus _ _ hs,small_nat,small_nat] at hi
  constructor
  · omega
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub_of_le _ _ le,plus _ _ hs,small_nat,small_nat]
    omega
end Seven.Pace

import PrimaryIndex
import ForestCover

namespace Seven.Forest.Primary
open Reflection Beginnings Scopes

def Block (lo hi : Nat) := ∀ n, lo ≤ n → n < hi → PaysSmall ⟨rows n,.whole⟩

def Residue (lo hi : Nat) :=
  ∀ i,lo ≤ i → i < hi → retained i=true → routed i=false →
    ∀ a ∈ demands table i,a∈obligations retained job → a.kind=.whole → PaysSmall a

theorem joinBlock (a : Block lo mid) (b : Block mid hi) : Block lo hi := by
  intro n l r
  by_cases e : n < mid
  · exact a n l e
  · exact b n (by omega) r

theorem joinResidue (a : Residue lo mid) (b : Residue mid hi) : Residue lo hi := by
  intro i l r
  by_cases e : i < mid
  · exact a i l e
  · exact b i (by omega) r

theorem joined (a : Block 0 35348) (b : Residue lo hi) : Interval table lo hi := by
  intro i l r yes x m real whole
  cases e : routed i with
  | false => exact b i l r yes e x m real whole
  | true =>
    simp only [routed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
    have ok := a (rowNo i) (Nat.zero_le _) e.1
    have pre : (rows (rowNo i)).IsPrefix x.rows := by
      unfold rows
      rw [e.2]
      exact initial 120 _ _ m
    exact Trunk.sub _ x ok rfl pre

theorem restValid (d : Reader α) (p : α) (hit : validHit d p) (fallback : validFallback d)
    (ok : restBatch d p lo hi bytes=true) : Residue lo hi := by
  intro i l r yes no x m real whole
  have mem : i ∈ List.range' lo (hi-lo) := List.mem_range'.mpr ⟨i-lo,by omega,by omega⟩
  obtain ⟨j,k,h⟩ := fed _ _ 0 bytes (beq_iff_eq.mp ok) mem
  simp only [restRoot,no,Bool.false_eq_true,oneRoot,yes,↓reduceIte] at h
  obtain ⟨u,pre,old|⟨z,ok⟩⟩ := walked d p 120 _ _ 20 j k h m whole
  · exact fallback x real whole old
  · exact Trunk.sub _ x (hit z u ok) rfl pre
end Seven.Forest.Primary

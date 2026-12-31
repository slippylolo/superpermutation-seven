import PathHigher
import PathReply
import LowFastProof
namespace Seven.Bell
open WholeGate Slab SwiftArms LongScan
open Except.Low (profile)
attribute [local irreducible] kit solve tolls ranges Sprint.graph

theorem twinMatch_ok (c : Code) (r : Lead.Record)
    (ok : twinMatch c r it = true) : dualValid c r profile=true := by
  by_cases md : r.mode=1
  case neg => simp [twinMatch,md] at ok
  have e : (task r (height r.size)).mode=1 := md
  simp only [twinMatch,md,↓reduceIte,fastTolls_eq,Bool.and_eq_true] at ok
  have rear := kit_ok ok.1.1.1
  have no := zero_ok rear ok.1.1.2
  have best : propose c (task r (height r.size)) (prepared c true) (rearBound c)=0 := by
    unfold propose
    dsimp only
    exact ite_eq_left (Bool.or_eq_true_iff.mpr (.inr no))
  have vg : validated c (solve c.unit c.cap (tolls c) it) = true :=
    Bool.and_eq_true_iff.mpr ok.1.2
  unfold rearBound at best
  have both : dualAuto c r 4 profile=true := by
    simp only [dualAuto,Bool.and_eq_true,best]
    refine ⟨⟨Bool.or_eq_true_iff.mpr (.inr no),?_⟩,?_⟩
    · simp only [dualTest,e,↓reduceIte,Int.sub_zero]
      refine runHigher c vg (Int.min_le_left _ _) ?_ (upperF c 4) (by omega) ok.2
      intro u s x n cv hi yes
      apply Bool.and_eq_true_iff.mpr
      by_cases low : x<24
      · have v : x<29 := by omega
        exact ⟨oldPass e rear cv (.inl (decide_eq_true (.inr (.inl low)))),
          lowPass e rear cv (.inl (decide_eq_true (.inr (.inl v))))⟩
      have h := (Bool.and_eq_true_iff.mp (yes.resolve_left (by omega))).1
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases h with ((bad|bad)|done)|run
      · omega
      · omega
      · exact ⟨oldPass e rear cv (.inl done.1),lowPass e rear cv (.inl done.2)⟩
      · exact ⟨oldPass e rear cv (.inr run),lowPass e rear cv (.inr run)⟩
    · simp only [LongScan.test,e,↓reduceIte,Int.sub_zero]
      refine runHigher c vg (Int.min_le_right _ _) ?_ (upperF c 4) (by omega) ok.2
      intro u s x n cv hi yes
      apply twoPass e rear cv
      rcases yes with low|pass
      · exact .inr (.inl low)
      have h := (Bool.and_eq_true_iff.mp pass).2
      simp only [Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with ((bad|low)|low)|run
      · omega
      · exact .inl low
      · exact .inr (.inl low)
      · exact .inr (.inr run)
  rw [dualAuto_eq (v:=profile) rfl rfl,Bool.and_eq_true] at both
  rw [dualValid_eq (v:=profile) rfl rfl,Bool.and_eq_true]
  exact ⟨both.1,Bool.or_eq_true_iff.mpr (.inr both.2)⟩
end Seven.Bell

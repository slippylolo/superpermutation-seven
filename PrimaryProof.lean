import PrimaryGroup
import Primary
import DResult
import StrideProof
import AStageView
import DartProof
import RecoilProof
import ReverseProof
import FleetProof
namespace Seven.Forest.Primary
open Reflection EndNames

theorem one_ok (d : Code) (yes : probe d=true) : PaysSmall ⟨d.label,.whole⟩ := by
  simp only [probe,arms,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨cy,⟨⟨⟨⟨ne,eco⟩,gen⟩,fw⟩,bw⟩⟩ := yes
  let z := DTable.simple d d.c.score
  have front := Dart.front_ok d _ _ _ fw
  rw [AStage.same] at front
  have valid := Fleet.check_ok d z _ (Turbo.initial (Tile.start d)) front
  have pass : DTable.testBack d (Tight.dues d) z=true := by
    rcases Bool.or_eq_true_iff.mp bw with fast | slow
    · rw [AStage.same] at fast
      exact ReverseArm.back_ok d (Recoil.check_ok d _ (Turbo.initial (Tile.start d)) fast)
    · exact DDelta.closeB z slow
  exact Discount.check_ok (longIfSplit EndNames.excluded) _ d z rfl ne ((credit_eq d).symm.trans eco)
    cy (AStage.check_ok d gen)
    (Stride.front_ok z valid) pass

theorem section_ok (h : play body lo hi=true) : Block lo hi := by
  intro n lower upper
  have ok := play_ok (j := n-lo) h (by omega)
  have paid := one_ok _ ok
  change PaysSmall ⟨rows (lo+(n-lo)),.whole⟩ at paid
  rwa [Nat.add_sub_of_le lower] at paid

theorem group_ok (h : grouped pages lo hi=true) : Block lo hi := by
  induction pages generalizing lo with
  | nil =>
    have eq : lo=hi := beq_iff_eq.mp h
    intro n l r
    omega
  | cons body bs ih =>
    have both := Bool.and_eq_true_iff.mp h
    exact joinBlock (section_ok both.1) (ih both.2)

end Seven.Forest.Primary

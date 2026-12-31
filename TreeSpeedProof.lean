import TreeSpeed
import ALaneProof
import FleetProof
import RecoilProof
import SponsorMarchProof
import SponsorFleetProof
import RippleProof
import PageProof
import PatronProof
namespace Seven.Forest.Speed
open EndNames Reflection

theorem boardEq (d : Code) : Turbo.shadow (TreeStart.fast d) = Tile.start d := by
  rw [TreeStart.fast_eq,Turbo.initial]
theorem stockEq (d : Code) (u : Turbo.Board) :
    Stock.direct d u = AStage.direct d (Turbo.shadow u) := by
  simp only [Stock.direct,Stock.tally,AStage.direct,AStage.tally,Turbo.allow]
theorem chartEq (d : Code) : chart d = AStage.direct d (Tile.start d) := by
  rw [chart,stockEq,boardEq]
theorem sheetEq (d : Code) : chart d = Turbo.stage (Tile.book d) := by
  rw [chartEq,AStage.same]
  rfl

theorem generic_ok (d : Code) (ok : generic d (chart d) (TreeStart.fast d)=true) :
    EndCost.generic (Front.graph d) = true := by
  rw [chartEq,TreeStart.fast_eq] at ok
  rcases Bool.or_eq_true_iff.mp ok with fast | full
  · exact ALane.check_ok d fast
  · exact AStage.check_ok d full

theorem front_ok (d : Code) (ok : forward d (chart d) (TreeStart.fast d)=true) :
    DTable.testFront d (Tight.dues d) (DTable.simple d d.c.score)=true := by
  rw [forward,sheetEq,SponsorMarch.walk_same] at ok
  apply Stride.front_ok
  exact Fleet.check_ok d _ _ (boardEq d) ok

theorem back_ok (d : Code) (ok : backward d (chart d) (TreeStart.fast d)=true) :
    DTable.testBack d (Tight.dues d) (DTable.simple d d.c.score)=true := by
  rw [backward,sheetEq,Ripple.same] at ok
  rcases Bool.or_eq_true_iff.mp ok with fast | slow
  · exact ReverseArm.back_ok d (Recoil.check_ok d _ (boardEq d) fast)
  · exact DDelta.closeB _ slow

theorem donate_ok (d : Code) (rs : Pattern) (h : donate d (chart d) rs=true) :
    Patron.test d (Tile.book d) rs=true := by
  rw [donate,sheetEq,SponsorMarch.same] at h
  exact SponsorFleet.check_ok d rs _ (boardEq _) h

theorem quickAccepted (s : RapidCycles.Slice) (d : Code) (f : Bill.field d)
    (yes : quickCard s d=true) : PaysSmall ⟨d.label,.whole⟩ := by
  simp only [quickCard,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨⟨ne,eco⟩,cy⟩,gen⟩,fw⟩,bw⟩ := yes
  exact Discount.check_ok (longIfSplit EndNames.excluded) _ d (DTable.simple d d.c.score)
    rfl ne (Bill.pay_ok f eco) (RapidCycles.cached_ok s d.c cy)
    (generic_ok d gen) (front_ok d fw) (back_ok d bw)
end Seven.Forest.Speed

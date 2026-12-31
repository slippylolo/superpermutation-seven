import SevenPlus.Sections
import SevenPlus.WholeCost
import SevenPlus.SoleResult
import SevenPlus.SoleLink
import SevenPlus.IntervalBound

namespace Seven.Tables
open WholeGate

theorem shortOK (cs : List Code) (pick : Nat → Witness)
    (all : cs.all Code.valid = true)
    (cov : matched cs.toArray pick = true) : Cuts.Early.Interval.ShortReduction := by
  have ok : ready cs.toArray := fun _ _ mem => lookup cs Code.valid all mem
  intro q ks ss ps act h low
  exact leavesLong ok cov Sole.cardCoverage Sole.fourValidated q h low

end Seven.Tables

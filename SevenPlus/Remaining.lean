import SevenPlus.Countermodel
import SevenPlus.TwoTests
import SevenPlus.StopDone
import SevenPlus.ExtendDone
import SevenPlus.Direct250

namespace Seven.Remaining
open Reflection Beginnings.Scopes

def tested (a : Scope) := a.kind = .stop ∨ a.kind = .extend ∨ a.rows ∈ Direct.labels

theorem tested_ok (a : Scope) (mem : a ∈ obligations Beginnings.retained job)
    (known : tested a) : PaysSmall a := by
  rcases known with stop|more|price
  · exact StopGate.stops a mem stop
  · exact Extend.extensions (longIfSplit EndNames.excluded) a mem more
  · exact Direct.accepted (longIfSplit EndNames.excluded) a price

theorem counterexample (w : W) (hw : Almanac.IsSuperpermutation 7 w)
    (short : w.length < 5902) : w.length = 5901 ∧ (Positive ∨ Large ∨ Unpaid tested) :=
  fromShort Tables.shortStrings Tables.longEnds Tables.shortEnds
    (longIfSplit EndNames.excluded) Beginnings.Scopes.completed tested tested_ok w hw short

theorem lower_of_exclusions (np : ¬Positive) (sm : ¬Large) (check : ¬Unpaid tested) :
    Almanac.LowerBoundAt 7 5902 := by
  intro w hw
  apply Nat.le_of_not_gt
  intro short
  rcases (counterexample w hw short).2 with h|h|h
  · exact np h
  · exact sm h
  · exact check h

theorem lower_of_prices (np : NoPositive) (rules : RemainingLosses)
    (prices : ∀ a ∈ obligations Beginnings.retained job, ¬tested a → PaysSmall a) :
    Almanac.LowerBoundAt 7 5902 := by
  apply profileTestsSuffice np rules
  intro a mem
  by_cases known : tested a
  · exact tested_ok a mem known
  · exact prices a mem known
end Seven.Remaining

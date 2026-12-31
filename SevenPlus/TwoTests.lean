import SevenPlus.ABounds
import SevenPlus.WBounds
import SevenPlus.PBounds
import SevenPlus.Residual
import SevenPlus.EndVerified
import SevenPlus.ScopedLoss
import SevenPlus.Verified

namespace Seven.Reflection
open Beginnings Beginnings.Scopes

theorem twoTestsSuffice (positive : NoPositive)
    (finalPrices : ∀ a ∈ obligations retained job, Pays a) :
    Almanac.LowerBoundAt 7 5902 :=
  conditionalScopes.2
    (preliminaryOfLow Tables.shortStrings Tables.longEnds Tables.shortEnds positive)
    (longIfSplit EndNames.excluded) finalPrices

theorem profileTestsSuffice (positive : NoPositive) (rules : RemainingLosses)
    (prices : ∀ a ∈ obligations retained job, PaysSmall a) :
    Almanac.LowerBoundAt 7 5902 :=
  twoTestsSuffice positive (fun a h => dischargeProfile rules (prices a h))

end Seven.Reflection

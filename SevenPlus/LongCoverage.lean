import SevenPlus.LeadCase
import SevenPlus.LeadChecked
import SevenPlus.NormalIntervals

namespace Seven.Lead
open Cuts.Early.Interval

theorem normal_checked (prices : Tests records) : NormalLongTests := normal _ ok.2 prices
theorem long_checked (prices : Tests records) : LongTests := longOfNormal (normal_checked prices)

end Seven.Lead

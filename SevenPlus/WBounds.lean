import SevenPlus.TableSound
import SevenPlus.Families
import SevenPlus.PaidW
import SevenPlus.CheckedW

namespace Seven.Tables

theorem shortStrings : Cuts.Early.Interval.ShortReduction :=
  shortOK tableW pick (fullyPaid tableW paidW) labelsW

end Seven.Tables

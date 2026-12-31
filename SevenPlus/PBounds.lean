import SevenPlus.TableSound
import SevenPlus.Bridges
import SevenPlus.PaidP
import SevenPlus.JoinsP
import SevenPlus.CheckedP

namespace Seven.Tables

theorem shortEnds : Cuts.Early.Interval.BridgeTests :=
  bothOK tableP (paid tableP paidP) joinsP labelsP

end Seven.Tables

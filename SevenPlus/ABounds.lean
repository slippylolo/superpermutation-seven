import SevenPlus.TableSound
import SevenPlus.Intervals
import SevenPlus.PaidA
import SevenPlus.PaidT
import SevenPlus.PathsA
import SevenPlus.PathsT
import SevenPlus.CheckedA

namespace Seven.Tables

theorem longEnds : Cuts.Early.Interval.NormalLongTests :=
  longOK allPaths (paid allPaths (allBoth economic tableA tableT paidA paidT))
    (allBoth paths tableA tableT pathsA pathsT) labelsA

end Seven.Tables

import SevenPlus.PathTest
import SevenPlus.LongGood
import SevenPlus.LongCoverage

namespace Seven.Tables
open WholeGate

theorem longOK (cs : List Code) (all : cs.all Code.payable = true)
    (pass : cs.all paths = true)
    (eq : cs.map Code.pieces = List.range Lead.records.size) :
    Cuts.Early.Interval.NormalLongTests := by
  apply Lead.normal_checked
  intro i rec k z l f b a e find v big h
  obtain ⟨c,pay,zero,len,m,ok⟩ := pathFromTable cs all _ pass eq find
  exact LongScan.valid_ok c h v big m len pay zero ok

end Seven.Tables

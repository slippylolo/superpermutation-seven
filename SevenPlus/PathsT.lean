import SevenPlus.QuickValidated
import SevenPlus.Sections
import SevenPlus.TableT
import PagesPathsT00





namespace Seven.Tables
open WholeGate

set_option maxRecDepth 8192 in
theorem pathsT : tableT.all paths = true :=
  allBoth paths _ _ pathsT00
    (allBoth paths _ _ pathsT01
    (allBoth paths _ _ pathsT02
    (allBoth paths _ _ pathsT03 pathsT04)))

end Seven.Tables

import SevenPlus.TableA
import SevenPlus.TableT
import SevenPlus.LeadChecked

namespace Seven.Tables

def allPaths (_load : Unit := ()) := tableA ++ tableT

theorem labelsA : allPaths.map WholeGate.Code.pieces = List.range Lead.records.size :=
  by native_decide

end Seven.Tables

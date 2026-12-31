import SevenPlus.DataT00
import SevenPlus.DataT01
import SevenPlus.DataT02
import SevenPlus.DataT03
import SevenPlus.DataT04

namespace Seven.Tables
open WholeGate

def tableT (_load : Unit := ()) : List Code :=
  DataT00 ++ (
  DataT01 ++ (
  DataT02 ++ (
  DataT03 ++ (
  DataT04))))

end Seven.Tables

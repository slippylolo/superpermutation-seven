import SevenPlus.DataW00
import SevenPlus.DataW01
import SevenPlus.DataW02
import SevenPlus.DataW03
import SevenPlus.DataW04
import SevenPlus.DataW05
import SevenPlus.DataW06
import SevenPlus.DataW07
import SevenPlus.DataW08

namespace Seven.Tables
open WholeGate

def tableW (_load : Unit := ()) : List Code :=
  DataW00 ++ (
  DataW01 ++ (
  DataW02 ++ (
  DataW03 ++ (
  DataW04 ++ (
  DataW05 ++ (
  DataW06 ++ (
  DataW07 ++ (
  DataW08))))))))

end Seven.Tables

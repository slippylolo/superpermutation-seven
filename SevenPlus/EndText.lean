import SevenPlus.PriceText
import SevenPlus.EndCode

namespace Seven.EndNames
open WholeGate (unpack decimal)

def literalToken (s : String) : Beginnings.Row :=
  let digits := s.toList.map (fun k => k.toNat-48)
  (digits.take 7, digits[7]?.getD 0)

def signed (s : String) := s.toInt?.getD 0

def card : List String → Code
  | [id,serial,crown,heavy,cost,ceiling,offset,x,mask,cap,fee,rows,prices] =>
    let rs := (rows.splitOn ",").map literalToken
    let c : WholeGate.Code :=
      ⟨decimal id,rs.length,decimal serial,decimal mask,crown=="1",false,100000,
          decimal cap,decimal fee,unpack prices⟩
    ⟨c,rs,decimal cost,signed offset,signed ceiling,signed x,heavy=="1"⟩
  | _ => default

def cards (s : String) := (s.splitOn "\n").map (fun row => card (row.splitOn " "))

end Seven.EndNames

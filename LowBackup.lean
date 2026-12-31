import LowStem
import ExceptReserve
import SevenPlus.Sprint

namespace Seven.Except

def backupLow (rec : Lead.Record) (v : Revision) (shift : Nat) :=
  let q := revised rec v
  Sprint.payable q && close q shift (fun _ C B => decide (5*(C:Int)+1-B ≥ 5)) &&
    Low.test q rec

def LowPass (c : WholeGate.Code) (rec : Lead.Record) :=
  Low.test c rec=true ∨ ∃ v h, backupLow rec v h=true

end Seven.Except

import SevenPlus.EndCode
import SevenPlus.EndList
import SevenPlus.TipData
import SevenPlus.MicroLine

namespace Seven.EndNames
def rowMask (r : Beginnings.Row) :=
  (Fast.reference Index.cls (fun _ => 1) (rank r.1) r.2).mask

def mask : Pattern → Nat
  | [] => 0
  | r::rs => rowMask r ||| mask rs

def gate (d : Code) :=
  d.c.mask == mask d.label &&
  (List.range 720).all (fun i => !d.c.mask.testBit i || d.c.p i == 0) &&
  decide ((d.c.unit:Int)*d.cost + d.c.total > (d.c.unit:Int)*137+d.x) &&
  MicroGate.lineCheck d.c

open Beginnings.Tip210 in
def cover (depth : Nat) (ds : List Code) :=
  (Beginnings.Short.candidates depth).all (fun t => t == tip || ds.any fun d => fits d false [] t) &&
  ds.any (fun d => fits d true [] tip) &&
  labels.all (fun l => ds.any fun d => fits d false l.prior tip)
end Seven.EndNames

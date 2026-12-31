import ExceptFlags
import BoundScan
namespace Seven.Except
open WholeGate

def joint (c : Code) (mask : Nat) :=
  (List.range 720).any (fun i => c.mask.testBit i && mask.testBit i)
def enlarged (c : Code) (mask : Nat) :=
  { c with mask := c.mask ||| mask }
def widened (c : Code) (mask : Nat) :=
  if joint c mask then enlarged c mask else c

def reg (k C B : Nat) (debt : Int) : Bounds :=
  let d := 5*(C:Int)+1-B
  if k=1 then ⟨1,3+C+4*d,35+d,136,137-C,debt,34⟩
  else ⟨2,if C+4*d≤30 then 25 else 28,0,136,136-C,debt,21⟩

def debts (x : Ticket) (c : Code) :=
  amount (Slab.pack x.mask) c.p - (c.unit:Int)*((x.cost:Int)-1)

def rescue (x : Ticket) (c : Code) (r : Lead.Record) :=
  let v := widened c x.mask
  let owed := debts x c
  decide (c.mask=r.mask ∧ c.rows=r.size ∧ c.excess=0) && Sprint.payable c &&
    LongScan.boundValid v r (reg 1 x.cost x.size owed) &&
    LongScan.boundValid v r (reg 2 x.cost x.size owed)
end Seven.Except

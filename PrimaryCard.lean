import PrimaryIndex
import CompactText
import Stride
import Brisk
import RapidCycles
import SevenPlus.EndGate

namespace Seven.Forest.Primary
open EndNames

private def price (b : ByteArray) (lane i : Nat) :=
  (b[i]?.getD 0).toNat + 64*(b[i+lane]?.getD 0).toNat + 4096*(b[i+2*lane]?.getD 0).toNat

def unpack (b : ByteArray) (m j n : Nat) : Array Nat := Id.run do
  let mut k := 615*j
  let mut values := Array.emptyWithCapacity 720
  for i in [:720] do
    if m.testBit i then values := values.push 0
    else
      values := values.push (price b (615*n) k)
      k := k+1
  return values

def propose (b : ByteArray) (lo n j : Nat) : Code :=
  let u := rows (lo+j)
  let m := mask u
  let c : WholeGate.Code := ⟨lo+j,u.length,26000,m,false,false,100000,76800,0,unpack b m j n⟩
  ⟨c,u,weight u,0,height u,-85000,false⟩

def cash (d : Code) :=
  decide (d.cost=weight d.label ∧ d.ceiling+d.offset=height d.label) &&
  d.c.mask == mask d.label &&
  (List.range 720).all (fun i => !d.c.mask.testBit i || d.c.p i == 0) &&
  decide ((d.c.unit:Int)*d.cost+d.c.total > (d.c.unit:Int)*137 + d.x)

def test (d : Code) :=
  let u := Tile.start d
  let dues := Tight.dues d
  let rates := EndCost.build 5040 fun v =>
    let p := Tight.read dues v
    Tile.Rates.mk p (Tile.cash p (Tile.allowed u (Tight.read Tile.classes v)))
  let t : Tile.Book := ⟨rates,d.c.unit,d.c.cap⟩
  let z := DTable.simple d 26000
  decide (d.label ≠ []) && cash d && RapidCycles.valid d.c &&
    Brisk.run t u &&
    Stride.testFront d u t z && DDelta.testBack d dues z

def run (payload : String) (lo hi : Nat) :=
  let n := hi-lo
  let b := CompactText.bytes payload
  b.size == 3*615*n && (List.range n).all (fun j=>test (propose b lo n j))
end Seven.Forest.Primary

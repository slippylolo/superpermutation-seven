import PrimaryCard

namespace Seven.Forest.Ticket
open EndNames

abbrev Generate := Pattern → Nat → Array UInt8 → Array Nat

def propose (u : Pattern) (code : Nat) (v : Array Nat) : Code :=
  let r := code/1000%1000
  let maximum := if r=0 then 76800 else 59000+(r/10%10)*4500
  let adjustment : Int := if r=0 then -85000 else (10000*(r%10)+75000*(r/100):Nat)-70000
  let subsidy := if code≥1500000000 then 24400 else 26000
  let c : WholeGate.Code :=
    ⟨0,u.length,subsidy,mask u,false,false,100000,maximum,0,v⟩
  ⟨c,u,weight u,0,height u,adjustment,false⟩

def accept (s : RapidCycles.Slice) (d : Code) :=
  let u := Tile.start d
  let dues := Tight.dues d
  let rates := EndCost.build 5040 fun v =>
    let p := Tight.read dues v
    Tile.Rates.mk p (Tile.cash p (Tile.allowed u (Tight.read Tile.classes v)))
  let book : Tile.Book := ⟨rates,d.c.unit,d.c.cap⟩
  let z := DTable.simple d d.c.score
  decide (d.label ≠ []) && Primary.cash d && RapidCycles.cached s d.c &&
    (decide (d.c.cap ≤ d.c.unit) && !(Tile.scan book (Tile.walk book 137) u 0 Tile.starts)[1024]) &&
    Stride.testFront d u book z && DDelta.testBack d dues z

structure Packet where
  data : Array UInt8
  schedules : Array Nat
  cache : RapidCycles.Slice
  generate : Generate

def octet (p : Packet) (j : Nat) := (p.data[j]?.getD 0).toNat
def length (p : Packet) (j : Nat) := octet p (j+2)+256*octet p (j+3)
def next (p : Packet) (j : Nat) := j+4+length p j
def direct (p : Packet) (pos : Nat) :=
  Array.ofFn fun i : Fin 720 =>
    let atPos := pos+3*i.val
    octet p atPos + 256*octet p (atPos+1)+65536*octet p (atPos+2)

def instanceAt (p : Packet) (j : Nat) (rs : Pattern) :=
  let mode := octet p (j+1)
  let code := p.schedules[mode%128]?.getD 0
  let v :=
    if mode ≥ 128 then direct p (j+4)
    else p.generate rs code (p.data.extract (j+4) (next p j))
  propose rs code v

def hit (p : Packet) (j : Nat) (rs : Pattern) := accept p.cache (instanceAt p j rs)

def reader (rare : List Pattern) : Reader Packet :=
  { tryAt := fun p j size => size == octet p j
    hit := hit
    next := next
    fallback := fun rs => decide (rs ∈ rare) }
end Seven.Forest.Ticket

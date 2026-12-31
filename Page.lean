import Ticket
import FastDigit
import Turbo
import Brisk
import ReverseArm
import SevenPlus.EndText
namespace Seven.Forest.Page
open EndNames
def schedules : Array Nat := #[45021,108043021,304045021,610035021,612033021,612034021,612043021,
   612045021,926043021,927035021,931033021,931034021,995034021,1059033021,
   1059034021,1059043021,1119034021,1509033021,1509034021,1509043021,1511033021,
   1511045021,1515035021,1515044021,1519033021,1519034021,1519035021,1519045021]

def proposal (p : Ticket.Packet) (j : Nat) (rs : Pattern) : Code :=
  let mode := Ticket.octet p (j+1)
  let code := p.schedules[mode%32]?.getD 0
  let base := Ticket.propose rs code #[]
  let offset := j+4
  if mode < 32 then
    let levels := Ticket.octet p offset
    let step := 100 * Ticket.octet p (offset+1)
    let cap := 100 * (Ticket.octet p (offset+2)+256*Ticket.octet p (offset+3))
    let digits := p.data.extract (offset+4) (Ticket.next p j)
    let v := Digit.prices base.c.mask base.cost (Int32.ofInt base.x)
      (Int32.ofNat step) (Int32.ofNat levels) digits
    {base with c := {base.c with cap, numbers := v}}
  else
    let v :=
      if mode < 64 then p.generate rs code (p.data.extract offset (Ticket.next p j))
      else Ticket.direct p offset
    {base with c := {base.c with numbers := v}}

def decideCard (s : RapidCycles.Slice) (d : Code) :=
  let u := Tile.start d
  let dues := Tight.dues d
  let rates := EndCost.build 5040 fun v =>
    let q := Tight.read dues v
    Tile.Rates.mk q (Tile.cash q (Tile.allowed u (Tight.read Tile.classes v)))
  let t : Tile.Book := ⟨rates,d.c.unit,d.c.cap⟩
  let z := DTable.simple d d.c.score
  decide (d.label ≠ []) && Primary.cash d && RapidCycles.cached s d.c &&
    Turbo.run t u && Stride.testFront d u t z && (ReverseArm.testBack d u t || DDelta.testBack d dues z)

def reader (special : List Pattern) : Reader Ticket.Packet :=
  { tryAt := fun p j size => size == Ticket.octet p j
    next := Ticket.next
    hit := fun p j rs => if Ticket.octet p (j+1)=255 then decide (rs ∈ special)
      else decideCard p.cache (proposal p j rs)
    fallback := fun _ => false }

def one (generate : Ticket.Generate) (special : List Pattern) (data : Array UInt8)
    (i j : Nat) :=
  if Primary.routed i || !Beginnings.retained i then some j
  else
    let x := table i
    let cache := RapidCycles.build (mask x.1)
    let p : Ticket.Packet := ⟨data,schedules,cache,generate⟩
    walk (reader special) p 120 (Beginnings.Scopes.job i x.2) x.1 20 j

def check (g : Ticket.Generate) (s : List Pattern) (lo hi : Nat) (data : Array UInt8) :=
  feed (one g s data) (List.range' lo (hi-lo)) 0 == some data.size

def empty : Ticket.Generate := fun _ _ _ => #[]
end Seven.Forest.Page

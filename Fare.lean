import Page
import DigitCurve
import Patron
import TreeSpeed
namespace Seven.Forest.Fare
open EndNames
abbrev Bytes := Array UInt8
abbrev Codes := Array Bytes

def byte (raw : Bytes) (i : Nat) : Nat := (raw[i]?.getD 0).toNat
def word (raw : Bytes) (i : Nat) := byte raw i + 256 * byte raw (i+1)
def long (raw : Bytes) (i : Nat) := word raw i + 65536 * byte raw (i+2)

structure Sponsor where
  d : Code
  t : Turbo.Book
  calendar : t = Speed.chart d
  cache : RapidCycles.Slice
  tested : Bool
  result : tested = Speed.eligible cache d t

def bind (s : RapidCycles.Slice) (d : Code) : Sponsor :=
  let t := Speed.chart d
  ⟨d,t,rfl,s,Speed.eligible s d t,rfl⟩

def nativePrices (raw : Bytes) (i : Nat) :=
  Array.ofFn fun j : Fin 720 => long raw (i+3*j.val)

def readCards (s : RapidCycles.Slice) (rs : Pattern) (raw : Bytes) (start : Nat) :
    Array Sponsor × Nat := Id.run do
  let mut out := #[]
  let mut i := start+1
  for _ in [:byte raw start] do
    let n := byte raw i
    let m := if n < 128 then n else 0
    let cap := long raw (i+1)
    let amount := long raw (i+4)
    let allow := Int.ofNat (long raw (i+7)) - 8388608
    let suffix := (List.range m).map fun r =>
      let u := i+10+r*8
      ((List.range 7).map (fun j => byte raw (u+j)), byte raw (u+7))
    let target := if n<128 then rs++suffix else rs.take (n-128)
    let c := Ticket.propose target 0 (nativePrices raw (i+10+8*m))
    let d := {c with c := {c.c with cap, score := amount}, x := allow}
    out := out.push (bind (if n<128 then s else RapidCycles.build d.c.mask) d)
    i := i+10+8*m+2160
  return (out,i)

structure Batch where
  packet : Ticket.Packet
  sponsors : Array Sponsor
  digits : Codes

def propose (b : Batch) (j : Nat) (rs : Pattern) : Code :=
  let p := b.packet
  let data := p.data
  let mode := byte data (j+1)
  if mode < 32 || 96 ≤ mode then
    let base := Bill.issue rs (p.schedules[mode%32]?.getD 0) #[]
    let levels := byte data (j+4)
    let step := 50 * byte data (j+5)
    let cap := 100 * word data (j+6)
    let digits := if mode < 32 then p.data.extract (j+8) (Ticket.next p j)
      else b.digits[long data (j+8)]?.getD #[]
    let v := Digit.expand base.c.mask base.cost (Int32.ofInt base.x)
      (Int32.ofNat step) (Int32.ofNat levels) digits
    {base with c := {base.c with cap, numbers := v}}
  else
    let code := p.schedules[mode%32]?.getD 0
    let v :=
      if mode < 64 then p.generate rs code (p.data.extract (j+4) (Ticket.next p j))
      else Ticket.direct p (j+4)
    Bill.issue rs code v

def inherit (a : Array Sponsor) (k : Nat) (rs : Pattern) :=
  match a[k]? with
  | some x => x.tested && Speed.donate x.d x.t rs
  | none => false

def hit (special : List Pattern) (b : Batch) (j : Nat) (rs : Pattern) :=
  let mode := byte b.packet.data (j+1)
  if mode=255 then decide (rs ∈ special)
  else if mode=254 then inherit b.sponsors (byte b.packet.data (j+4)) rs
  else Speed.quickCard b.packet.cache (propose b j rs)

def reader (special : List Pattern) : Reader Batch :=
  { tryAt := fun b j size => size == Ticket.octet b.packet j
    next := fun b j => Ticket.next b.packet j
    hit := hit special
    fallback := fun _ => false }

section
open Beginnings Scopes
variable (d : Reader Batch) (p : Batch)
def leaves : Nat → Tree → List Row → Nat → Nat → Option Nat
  | 0,_,_,_,j => some j
  | _+1,.both,_,_,j => some j
  | _+1,.forbid ..,_,_,j => some j
  | _+1,.whole,h,size,j =>
    if reached d p h size j then some (d.next p j)
    else if d.fallback h.reverse then some j else none
  | n+1,.split _ xs,h,size,j =>
    feed (fun e => leaves n e.2 (e.1::h) (size+1)) xs j

end

def one (generate : Ticket.Generate) (special : List Pattern) (data : Bytes)
    (code : Codes) (i j : Nat) :=
  if Primary.routed i || !Beginnings.retained i then some j
  else
    let x := table i
    let cache := RapidCycles.build (fastMask x.1)
    let p : Ticket.Packet := ⟨data,Page.schedules,cache,generate⟩
    let r := readCards cache x.1.reverse data j
    leaves (reader special) ⟨p,r.1,code⟩ 120 (Beginnings.Scopes.job i x.2) x.1 20 r.2

def check (g : Ticket.Generate) (s : List Pattern) (lo hi : Nat) (data : Bytes) (code : Codes) :=
  feed (one g s data code) (List.range' lo (hi-lo)) 0 == some data.size
end Seven.Forest.Fare

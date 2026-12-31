import SevenPlus.Quick
namespace Seven.Slab
open WholeGate Quick
structure Bits where
  b0 : UInt64
  b1 : UInt64
  b2 : UInt64
  b3 : UInt64
  b4 : UInt64
  b5 : UInt64
  b6 : UInt64
  b7 : UInt64
  b8 : UInt64
  b9 : UInt64
  b10 : UInt64
  b11 : UInt64

def pack (x : Nat) : Bits := ⟨UInt64.ofNat (x >>> 0),
   UInt64.ofNat (x >>> 64),
   UInt64.ofNat (x >>> 128),
   UInt64.ofNat (x >>> 192),
   UInt64.ofNat (x >>> 256),
   UInt64.ofNat (x >>> 320),
   UInt64.ofNat (x >>> 384),
   UInt64.ofNat (x >>> 448),
   UInt64.ofNat (x >>> 512),
   UInt64.ofNat (x >>> 576),
   UInt64.ofNat (x >>> 640),
   UInt64.ofNat (x >>> 704)⟩

@[inline] def join (x y : Bits) : Bits := ⟨x.b0 ||| y.b0,
   x.b1 ||| y.b1,
   x.b2 ||| y.b2,
   x.b3 ||| y.b3,
   x.b4 ||| y.b4,
   x.b5 ||| y.b5,
   x.b6 ||| y.b6,
   x.b7 ||| y.b7,
   x.b8 ||| y.b8,
   x.b9 ||| y.b9,
   x.b10 ||| y.b10,
   x.b11 ||| y.b11⟩

@[inline] def overlap (x y : Bits) :=
  ((x.b0 &&& y.b0) |||
   (x.b1 &&& y.b1) |||
   (x.b2 &&& y.b2) |||
   (x.b3 &&& y.b3) |||
   (x.b4 &&& y.b4) |||
   (x.b5 &&& y.b5) |||
   (x.b6 &&& y.b6) |||
   (x.b7 &&& y.b7) |||
   (x.b8 &&& y.b8) |||
   (x.b9 &&& y.b9) |||
   (x.b10 &&& y.b10) |||
   (x.b11 &&& y.b11)) != 0
structure Node where
  v : Nat
  k : Nat
  info : Fast.Info
  bits : Bits

abbrev Agenda := List Node

def root (c : Code) (g : Grid) (v : Nat) : Agenda :=
  ((List.range 6).reverse.map (fun i => let r := atRow c g v (i+1); Node.mk v (i+1) r (pack r.mask))).filter
    (fun r => r.info.distinct && decide (c.unit < c.cap+r.info.pay))

def ahead (r s : Node) := decide (s.info.pay ≤ r.info.pay)
def sorted (rs : Agenda) := rs.mergeSort ahead

def starts (v : Nat) :=
  let t := targets v
  [t.a,t.b,t.c,t.d,t.e]

def memo (f : Nat → α) := Array.ofFn (fun v : Fin 5040 => f v.val)
@[inline] def lookup (a : Array α) (f : Nat → α) (v : Nat) :=
  if h : v < a.size then a[v] else f v

def successors (c : Code) (g : Grid) (v : Nat) :=
  sorted ((starts v).flatMap (root c g))

def adjacent (c : Code) (g : Grid) (e : Array Agenda) (v k : Nat) : Agenda :=
  let r := atRow c g v k
  if !r.distinct || decide (c.cap+r.pay ≤ c.unit) then [] else
  (lookup e (successors c g) r.last).filter (fun s => r.mask &&& s.info.mask == 0)

abbrev Cache := Array (Array Agenda)
def links (c : Code) (g : Grid) : Cache :=
  let roots := memo (root c g)
  let edges := memo fun v => sorted ((starts v).flatMap (lookup roots (root c g)))
  Sole.grid 7 (adjacent c g edges)

@[inline] def fetch (a : Cache) (v k : Nat) : Option Agenda :=
  if h : v < a.size then
    if j : k < a[v].size then some a[v][k] else none
  else none

def go (unit m : Nat) (a : @& Cache) (fuel : Nat) (queue : @& Agenda) (used : @& Bits) (gas : Nat) : Bool :=
  match fuel,queue with
  | 0,_ => false
  | _+1,[] => true
  | n+1,r::rs =>
    if gas + r.info.pay ≤ unit then true else
    let step :=
      if overlap used r.bits then true else
      let z := gas+r.info.pay-unit
      if z > m then false else
      match fetch a r.v r.k with
      | none => false
      | some more => go unit m a n more (join used r.bits) z
    step && go unit m a n rs used gas

def payable (c : Code) : Bool :=
  let g := populate c
  decide (c.cap ≤ c.unit) &&
  (List.range 720).all (fun i => (c.p i == 0) == c.mask.testBit i) &&
  (List.range 840).all (c.lineTest {c.ordinary with get := atRow c g}) &&
  let a := links c g
  (List.range 5040).all fun v => go c.unit c.cap a 720 (sorted (root c g v)) (pack 0) 0

end Seven.Slab

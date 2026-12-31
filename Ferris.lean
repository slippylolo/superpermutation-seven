import SevenPlus.Sprint

namespace Seven.PositiveBridge.Ferris
open Sprint Slab WholeGate

def limb (s : Bits) : Nat → UInt64
  | 0 => s.b0 | 1 => s.b1 | 2 => s.b2 | 3 => s.b3
  | 4 => s.b4 | 5 => s.b5 | 6 => s.b6 | 7 => s.b7
  | 8 => s.b8 | 9 => s.b9 | 10 => s.b10 | _ => s.b11

def contains (s : Bits) (i : Nat) := (limb s (i/64)).toNat.testBit (i%64)

def minimum : List Nat → Nat
  | [] => 0
  | [a] => a
  | a::b::xs => min a (minimum (b::xs))

def scope (n b : Nat) :=
  let g := (b:Int)-1-5*((n:Int)+1)
  let c := (n:Int)+1
  decide (29 ≤ c ∧ c ≤ 119 ∧ 0 < g ∧ 25 ≤ c-4*g ∧ c-2*g ≤ 72 ∧ 35 ≤ 137-c+g)

def matched (own : List Code) (s : Bits) (n : Nat) :=
  own.any fun q => q.rows == n+1 &&
    (List.range 720).all (fun i => q.mask.testBit i == contains s i)

def close (c : Code) (w : Int) (own : List Code) (s : Bits) (n : Nat) :=
  let ids := (List.range 720).filter (contains s)
  let prices := ids.map c.p
  !scope n ids.length || decide ((prices.sum:Int)-minimum prices-(c.unit:Int)*n < w) ||
    matched own s n

@[inline] def back (first x : Nat) := first ≤ x && x ≤ first+6
@[inline] def returns (first : Nat) (t : Sprint.Node) :=
  back first t.a || back first t.b || back first t.c || back first t.d || back first t.e

def cost (c : Code) (floor drop v : Nat) : Nat → Sprint.Charge
  | 0 => ⟨0,0⟩
  | k+1 =>
    let r := cost c floor drop (Index.turn v) k
    let y := c.p (Quick.klass v)
    ⟨max y floor - drop + r.pay, (y==0).toNat+r.zeros⟩

def entry (c : Code) (floor drop v k : Nat) : Sprint.Charge :=
  if k=0 then ⟨0,7⟩ else cost c floor drop v k

structure Search where
  pay : Array Sprint.Charge
  early : Nat
  unit : Nat
  final : Bits → Nat → Bool

def walk (a : @& Search) (first fuel depth i : Nat)
    (seen : @& Bits) (zeros gas : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel+1 =>
    if h : i < a.pay.size then
      let r := a.pay[i]
      let u := if depth < 28 then a.early else a.unit
      if gas+r.pay ≤ u || r.zeros == 7 then true else
      if j : i < graph.size then
        let t := graph[i]
        let z := zeros+r.zeros
        let doStep :=
          if z > 1 then true else
          if overlap seen t.mark then true else
          let q := gas+r.pay-u
          let s := join seen t.mark
          let n := depth+1
          (n<28 || !returns first t || a.final s n) &&
          (n == 118 || (walk a first fuel n t.a s z q && walk a first fuel n t.b s z q &&
            walk a first fuel n t.c s z q && walk a first fuel n t.d s z q &&
            walk a first fuel n t.e s z q))
        doStep && walk a first fuel depth (i-1) seen zeros gas
      else false
    else false

def discount (w : Int) (f : Nat) := (-(w+f)).toNat/28+1

def setup (c : Code) (own : List Code) (w : Int) (f d : Nat) :=
  let unit := c.unit-21*d
  Search.mk (grid (entry c f (4*d))) (unit-discount w f) unit (close c w own)

def verify (c : Code) (own : List Code) (w : Int) (f d : Nat) :=
  let t := setup c own w f d
  decide (21*d+discount w f ≤ c.unit) &&
  (List.range 5040).all (fun v => walk t (key v 0) 720 0 (key v 6) (pack 0) 0 1)
end Seven.PositiveBridge.Ferris

namespace Seven.PositiveBridge.Ferris.FastSweep
open Sprint Slab Ridge
def zipCharge (c : Charge) : UInt32 :=
  UInt32.ofNat (min 400000000 c.pay * 8 + min 7 c.zeros)
def priceGrid (a : Search) : Ridge.Grid :=
  Vector.ofFn (fun i => zipCharge (a.pay[i.val]?.getD ⟨0,7⟩))
@[inline] def returnsFast (v : Nat) (t : Edge) :=
  back v t.a.val.toNat || back v t.b.val.toNat || back v t.c.val.toNat ||
    back v t.d.val.toNat || back v t.e.val.toNat

def fly (g : @& Vector Edge 35280) (p : @& Ridge.Grid)
    (first : @& Nat) (u v : UInt32)
    (n : @& List Unit) (i : Ix) (s : Mask) (d z x : UInt32) : Mask :=
  match n with
  | [] => s.set 721 true
  | _::ns =>
    let r := read p i
    let q := x+r/8
    if q≤u || r == 7 then s else
    let t := read g i
    if get s t.j0 then s else
    let w := z+r%8
    let result :=
      if w>1 then s else
      if meet s t then s else
      let y := q-u
      let e := d+1
      let h := if e<28 then u else v
      if y>100000000 || (e≥28 && returnsFast first t) then s.set 721 true else
      let b := change s t true
      if e==118 then change b t false else
      let b := fly g p first h v ns t.a b e w y
      let b := fly g p first h v ns t.b b e w y
      let b := fly g p first h v ns t.c b e w y
      let b := fly g p first h v ns t.d b e w y
      let b := fly g p first h v ns t.e b e w y
      change b t false
    fly g p first u v ns t.prev result d z x

def runRoot (a : Search) (p : Ridge.Grid) (s : Mask) (i : Ix) : Mask :=
  if s[721] then s else
  let first := nat i-6
  let b := fly board p first a.early.toUInt32 a.unit.toUInt32 Ridge.limit i s 0 0 1
  if b[721] && Ferris.walk a first 720 0 (nat i) (pack 0) 0 1 then Vector.replicate 722 false else b

def quick (a : Search) :=
  let p := priceGrid a
  Ridge.checked && decide (a.early ≤ 100000000 ∧ a.unit ≤ 100000000) &&
  !(rootIds.foldl (runRoot a p) (Vector.replicate 722 false))[721]
def verifyFast (c : WholeGate.Code) (own : List WholeGate.Code) (w : Int) (f d : Nat) :=
  decide (21*d+discount w f ≤ c.unit) && quick (setup c own w f d)
end Seven.PositiveBridge.Ferris.FastSweep

namespace Seven.PositiveBridge.Ferris.FastSweep
open Ridge Sprint WholeGate
def encTilt (c : Code) (f d i : Nat) :=
  (8*(max (c.p i) f - d)+(c.p i==0).toNat).toUInt32
def prices (c : Code) (f d : Nat) := Vector.ofFn fun i : Fin 721 => encTilt c f d i.val
def fused (c : Code) (f d : Nat) :=
  let t := prices c f d
  cache.map (fun l=> if l.isEmpty then 7 else add t l 0)
def root (old : Thunk Search) (u v : UInt32) (p : Ridge.Grid) (s : Mask) (i : Ix) :=
  if s[721] then s else
  let first := nat i-6
  let b := fly board p first u v Ridge.limit i s 0 0 1
  if b[721] && Ferris.walk old.get first 720 0 (nat i) (Slab.pack 0) 0 1 then Vector.replicate 722 false else b

def checkCard (c : Code) (own : List Code) (w : Int) (f d : Nat) :=
  let unit := c.unit-21*d
  let start := unit-discount w f
  let cold := Thunk.mk fun _ => setup c own w f d
  (small && safe c && decide (f≤50000000)) &&
  (decide (21*d+discount w f ≤ c.unit) &&
    (Ridge.checked && decide (start ≤ 100000000 ∧ unit ≤ 100000000) &&
      !(rootIds.foldl (root cold start.toUInt32 unit.toUInt32 (fused c f (4*d)))
        (Vector.replicate 722 false))[721]))
end Seven.PositiveBridge.Ferris.FastSweep

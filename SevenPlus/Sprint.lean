import SevenPlus.Slab

namespace Seven.Sprint
open Quick Slab WholeGate

def raw := Fast.reference klass (fun _ => 1)
def geom (_defer : Unit := ()) := Sole.grid 7 raw
def original := Sole.read geom raw

def limit (mask v : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if mask &&& (original v (k+1)).mask = 0 then k+1 else limit mask v k

def key (v k : Nat) := 7*v+k
def address (mask v : Nat) := key v (limit mask v 6)

structure Node where
  mark : Bits
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def node (v k : Nat) :=
  let r := original v k
  let t := targets r.last
  let dst := address r.mask
  Node.mk (pack r.mask) (dst t.a) (dst t.b) (dst t.c) (dst t.d) (dst t.e)

def grid (f : Nat → Nat → α) := Array.ofFn (fun i : Fin 35280 => f (i.val/7) (i.val%7))
def graph (_defer : Unit := ()) := grid node

structure Charge where
  pay : Nat
  zeros : Nat

def costs (c : Code) (v : Nat) : Nat → Charge
  | 0 => ⟨0,0⟩
  | k+1 =>
    let r := costs c (Index.turn v) k
    let y := c.p (klass v)
    ⟨y+r.pay,(y==0).toNat + r.zeros⟩

def charges (c : Code) := grid (costs c)

def walk (u m : Nat) (pay : @& Array Charge) (n i : Nat)
    (seen : @& Bits) (zeros gas : Nat) : Bool :=
  match n with
  | 0 => false
  | n+1 =>
    if h : i < pay.size then
      let r := pay[i]
      if gas+r.pay ≤ u then true else
      if j : i < graph.size then
        let t := graph[i]
        let z := zeros+r.zeros
        let doStep :=
          if z > 1 then true else
          if overlap seen t.mark then true else
          let q := gas+r.pay-u
          if q > m then false else
          let s := join seen t.mark
          walk u m pay n t.a s z q && walk u m pay n t.b s z q &&
          walk u m pay n t.c s z q && walk u m pay n t.d s z q && walk u m pay n t.e s z q
        doStep && walk u m pay n (i-1) seen zeros gas
      else false
    else false

def classic (c : Code) : Bool :=
  decide (c.cap ≤ c.unit) &&
  (List.range 720).all (fun i => (c.p i == 0) == c.mask.testBit i) &&
  (List.range 840).all (c.lineTest {c.ordinary with get := Fast.reference klass c.p}) &&
  let a := charges c
  (List.range 5040).all fun v => walk c.unit c.cap a 720 (key v 6) (pack 0) 0 0

end Seven.Sprint

namespace Seven.Ridge
open WholeGate Quick Slab Sprint
abbrev Ix := {i : UInt16 // i.toUSize.toNat < 35280}
def ix (n : Nat) : Ix :=
  if h : (UInt16.ofNat n).toUSize.toNat < 35280 then ⟨_,h⟩ else ⟨0, by decide⟩
abbrev Spot := {j : UInt16 // j.toUSize.toNat < 721}
abbrev Mask := Vector Bool 722
def makeSpot (i : Nat) : Spot :=
  if h : i.toUInt16.toUSize.toNat < 721 then ⟨_,h⟩ else ⟨0,by decide⟩
structure Edge where
  j0 : Spot
  j1 : Spot
  j2 : Spot
  j3 : Spot
  j4 : Spot
  j5 : Spot
  a : Ix
  b : Ix
  c : Ix
  d : Ix
  e : Ix
  prev : Ix
def edge (i : Nat) (t : Sprint.Node) : Edge :=
  let v := i/7
  let j := fun x => if x < i%7 then makeSpot (klass (v-v%6+(v+x)%6)) else makeSpot (klass v)
  ⟨j 0,j 1,j 2,j 3,j 4,j 5,ix t.a,ix t.b,ix t.c,ix t.d,ix t.e,ix (i-1)⟩
def board := Vector.ofFn (fun i : Fin 35280 => edge i (node (i.val/7) (i.val%7)))

def rows (c : Code) := Vector.ofFn fun i : Fin 35280 =>
  let r := costs c (i.val/7) (i.val%7)
  UInt32.ofNat (min 400000000 r.pay * 8 + min 7 r.zeros)
def rootIds := (List.range 5040).map fun v => ix (key v 6)
def limit := List.replicate 720 ()
abbrev Grid := Vector UInt32 35280
@[inline] def read (a : @& Vector α 35280) (i : Ix) : α := a.toArray.uget i.val.toUSize (by simpa only [Vector.size_toArray] using i.property)
@[always_inline] def set (b : Mask) (j : Spot) (v : Bool) : Mask := ⟨b.toArray.uset j.val.toUSize v (by simp only [Vector.size_toArray]; have := j.property;omega),by simp only [Array.size_uset,Vector.size_toArray]⟩
@[always_inline] def get (b : @& Mask) (j : Spot) : Bool := b.toArray.uget j.val.toUSize (by simp only [Vector.size_toArray];have := j.property;omega)
@[always_inline] def change (b : Mask) (t : @& Edge) (v : Bool) :=
  set (set (set (set (set (set b t.j0 v) t.j1 v) t.j2 v) t.j3 v) t.j4 v) t.j5 v
@[always_inline] def meet (b : @& Mask) (t : @& Edge) :=
  get b t.j0 || get b t.j1 || get b t.j2 || get b t.j3 || get b t.j4 || get b t.j5
def kids (t : Edge) := [t.a,t.b,t.c,t.d,t.e]
def spots (t : Edge) := [t.j0,t.j1,t.j2,t.j3,t.j4,t.j5]
def nat (i : Ix) := i.val.toUSize.toNat
def idx (j : Spot) := j.val.toUSize.toNat

def valid (v k : Nat) :=
  let i := ix (key v k)
  let t := read board i
  let r := original v k
  let a := targets r.last
  nat i == key v k &&
  (k == 0 || (nat t.prev == key v (k-1) &&
    (kids t).map nat == [a.a,a.b,a.c,a.d,a.e].map (address r.mask) &&
    (spots t).all (fun j => r.mask.testBit (idx j)) &&
    (List.range k).all (fun j => (original v (j+1)).mask.testBit (idx t.j0))))
def checked := (List.range 5040).all (fun v => (List.range 7).all (valid v))

def walk (u m : UInt32) (g : @& Vector Edge 35280) (p : @& Grid)
    (n : @& List Unit) (i : Ix) (s : Mask) (z x : UInt32) : Mask :=
  match n with
  | [] => s.set 721 true
  | _::ns =>
    let r := read p i
    if x + r/8 ≤ u then s else
    let t := read g i
    if get s t.j0 then s else
    let w := z+r%8
    let b :=
      if w > 1 then s else
      if meet s t then s else
      let q := x + r/8 - u
      if q > m then s.set 721 true else
      let b := change s t true
      let b := walk u m g p ns t.a b w q
      let b := walk u m g p ns t.b b w q
      let b := walk u m g p ns t.c b w q
      let b := walk u m g p ns t.d b w q
      let b := walk u m g p ns t.e b w q
      change b t false
    walk u m g p ns t.prev b z x
def prices (c : Code) (i : Nat) :=
  let t := costs c (6*i) 6
  decide (1 < t.zeros) || (List.range 6).all fun j =>
    decide (t.pay ≤ c.unit+c.excess+c.p (klass (6*i+j)))
def search (c : Code) (p : Grid) :=
  !(rootIds.foldl (fun s i => walk c.unit.toUInt32 c.cap.toUInt32 board p limit i s 0 0) (Vector.replicate 722 false))[721]
def fill (v : Nat) : Nat → List Spot
  | 0 => []
  | k+1 => makeSpot (Quick.klass v) :: fill (Index.turn v) k
def cache := Vector.ofFn (fun i : Fin 35280 => fill (i.val/7) (i.val%7))
def enc (c : Code) (i : Nat) :=
  let p := c.p i
  (8*(min p 50000000) + (p==0).toNat).toUInt32
def packed (c : Code) := Vector.ofFn fun i : Fin 721 => enc c i.val
def add (t : @& Vector UInt32 721) (js : @& List Spot) (a : UInt32) : UInt32 :=
  match js with
  | [] => a
  | j::xs => add t xs (a+t.toArray.uget j.val.toUSize (by simp only [Vector.size_toArray];exact j.property))
def fastRows (c : Code) :=
  let t := packed c
  cache.map fun l => add t l 0
def small := (List.range 5040).all fun v => decide (Quick.klass v < 720)
def safe (c : Code) := (List.range 720).all fun i => decide (c.p i ≤ 50000000)

def quickRows (c : Code) := if small && safe c then fastRows c else rows c
def payable (c : Code) :=
  checked && decide (c.cap ≤ c.unit ∧ c.unit ≤ 100000000) &&
  (List.range 720).all (fun i => (c.p i == 0) == c.mask.testBit i) &&
  (List.range 840).all (prices c) && search c (quickRows c)
end Seven.Ridge

namespace Seven.Sprint
def payable (c : WholeGate.Code) := Ridge.payable c || classic c
end Seven.Sprint

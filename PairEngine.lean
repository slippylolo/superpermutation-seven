import SevenPlus.Slab
namespace Seven.PositiveBridge.PairPay
open WholeGate

def index (back : Bool) := if back then Index.cls ∘ Index.reverse else Index.cls
def flag (mask key : Nat) := if mask.testBit key then 0 else 1

def price (d : Code) (a b key : Nat) :=
  d.p key*64 + (a.testBit key).toNat*8 + (b.testBit key).toNat

def charges (d : Code) (a b : Nat) := Array.ofFn fun i : Fin 720 => price d a b i

def row (key : Nat → Nat) (v : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => key v :: row key (Index.turn v) k

structure Route where
  keys : List Nat
  mask : Slab.Bits
  dst : Quick.Five

def route (rev : Bool) (v k : Nat) :=
  let info := Fast.reference (index rev) (fun _ => 1) v k
  Route.mk (row (index rev) v k) (Slab.pack info.mask) (Quick.five info.last)

def forwards (_defer : Unit := ()) := Sole.grid 7 (route false)
def backwards (_defer : Unit := ()) := Sole.grid 7 (route true)
abbrev Grid := Array (Array Route)
def graph (rev : Bool) := if rev then backwards else forwards

@[inline] def takeCharge (a : Array Nat) (f : Nat → Nat) (i : Nat) :=
  if h : i < a.size then a[i] else f i

def sumCharge (a : @& Array Nat) (f : @& Nat → Nat) : List Nat → Nat
  | [] => 0
  | i::rs => takeCharge a f i + sumCharge a f rs

def run (g : @& Grid) (a : @& Array Nat) (f : @& Nat → Nat) (unit stop : Nat) :
    Nat → Nat → Nat → Slab.Bits → Nat → Nat → Nat → Bool
  | 0,_,_,_,_,_,_ => false
  | _+1,0,_,_,_,_,_ => true
  | n+1,k+1,v,seen,x,y,gas =>
    if h : v < g.size then
      if b : k+1 < g[v].size then
        let r := g[v][k+1]
        let w := sumCharge a f r.keys
        if gas + w / 64 ≤ unit then true else
          let score := gas + w / 64 - unit
          let j := x + w / 8 % 8
          let i := y + w % 8
          let next :=
            if j > 1 || i > 1 || Slab.overlap seen r.mask then true else
            if score > stop then false else
              let used := Slab.join seen r.mask
              let t := r.dst
              run g a f unit stop n 6 t.a used j i score &&
              run g a f unit stop n 6 t.b used j i score &&
              run g a f unit stop n 6 t.c used j i score &&
              run g a f unit stop n 6 t.d used j i score &&
              run g a f unit stop n 6 t.e used j i score
          next && run g a f unit stop n k v seen x y gas
      else false
    else false

def overlapSeed (a b : Nat) :=
  ((List.range 720).any fun i => a.testBit i && b.testBit i).toNat

def checkNum (d : Code) (a b : Nat) (left right : List Nat) (allow : Nat) :=
  let store := charges d a b
  let f := price d a b
  let plain := run forwards store f d.unit d.cap 721 6
  let empty := Slab.pack 0
  let common := overlapSeed a b
  let side := fun (back : Bool) (ends : List Nat) =>
    let probe := run (graph back) store f d.unit d.cap 721 6
    ends.all fun e => Fast.all5 fun i =>
      probe (Index.next e i) empty common 1 (d.cap-allow)
  decide (d.cap ≤ d.unit) &&
    (List.range 5040).all (fun v => plain v empty 0 0 0) &&
    (decide (d.cap ≤ allow) || (side true left && side false right))

end Seven.PositiveBridge.PairPay

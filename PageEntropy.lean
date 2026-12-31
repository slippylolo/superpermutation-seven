import BitLanes
namespace Seven.Entropy

structure State where
  mean : Int32 := 0
  dev : Int32 := 0
  slow : Int32 := 0
  last : Int32 := 0
  deriving Inhabited

@[inline] def abs32 (x : Int32) := if x < 0 then -x else x

@[inline] def add (s : State) (p : Int32) : State :=
  ⟨(5*s.mean+p)/6,(5*s.dev+abs32 (p-s.mean))/6,(19*s.slow+p)/20,p⟩

def symbols : Array Int32 := #[0,33,54,68,78,86,93,100,107,114,122,132,146,167,200]

def norm (k step : Nat) (y : UInt8) : Int32 :=
  let u := if k == 15 && step ≤ 200 then 2*(symbols[y.toNat]! - 100)
           else 2*Int32.ofNat y.toNat + 1 - Int32.ofNat k
  min 511 (max (-511) (u*Int32.ofNat step/30))

@[inline] def feature (s : @& State) (col : UInt8) : Int32 :=
  if col == 1 then s.mean/16
  else if col == 2 then s.dev/16
  else if col == 3 then s.last/32
  else if col == 4 then abs32 (s.last-s.mean)/16
  else if col == 5 then (3*s.mean+s.last)/64
  else if col == 6 then s.slow/16
  else if col == 7 then (s.mean+s.slow)/32
  else abs32 (s.mean-s.slow)/16

inductive Node where
  | branch (col : UInt8) (pivot : Int32) (a b : Nat)
  | leaf (data : Array UInt32)
  deriving Inhabited

structure Table where
  nodes : Array Node
  roots : Array Nat

def leaf (freqs : List Nat) : Node := Id.run do
  let mut a := Array.emptyWithCapacity 1024
  let mut y := 0
  for count in freqs do
    let code := ((count*1024+a.size)*64+y).toUInt32
    for _ in [:count] do a := a.push code
    y := y+1
  return .leaf a

def ints (line : String) : List Nat :=
  (line.splitOn " ").map (fun v => v.toNat?.getD 0)

def readNode (line : String) : Node :=
  match ints line with
  | 0 :: freqs => leaf freqs
  | [col,i,a,b] => .branch col.toUInt8 (Int32.ofNat i - 32) a b
  | _ => .leaf #[]

def readTable (text : String) : Table :=
  match text.splitOn "\n" with
  | [] => ⟨#[],#[]⟩
  | first :: rest => ⟨(rest.map readNode).toArray,(ints first).toArray⟩

def lookup (ns : @& Array Node) (s : @& State) (q slot : Nat) (stepped : Int32) : Nat → UInt32
  | 0 => 0
  | fuel+1 =>
    match ns[q]! with
    | .leaf a => a[slot]!
    | .branch c v i j => lookup ns s (if (if c == 9 then stepped else feature s c) ≤ v then i else j) slot stepped fuel

@[inline] def read (b : ByteArray) (i : Nat) : UInt32 :=
  let z := b[i]!.toUInt32
  z - (if z > 92 then 35 else if z > 34 then 34 else 33)

abbrev Key := Nat × Nat × Nat

def decode (table : Table) (data : String) (keys : Array Key) : Array (Array UInt8) := Id.run do
  let b := data.toUTF8
  let mut states := Array.replicate 720 ({} : State)
  let mut result := Array.emptyWithCapacity keys.size
  let mut x : UInt32 := 0
  for i in [:5] do x := x*92 + read b i
  let mut pos := 5
  for (mask,k,step) in keys do
    let lanes := BitLanes.lanes mask
    let q := table.roots[if k > 15 then k+1 else if k == 15 && step ≤ 200 then 16 else k]!
    let stepped := Int32.ofNat (min 63 (step/(if step ≤ 200 then 10 else 100)))
    let mut out := Array.emptyWithCapacity 600
    for i in [:720] do
      let s := states[i]!
      if BitLanes.has lanes i then
        states := states.set! i (Seven.Entropy.add s 0)
        continue
      let slot := x &&& 1023
      let info := lookup table.nodes s q slot.toNat stepped 12
      let y := (info &&& 63).toUInt8
      x := (x >>> 10)*(info >>> 16)+slot-((info >>> 6) &&& 1023)
      if x < 8388608 then
        x := x*92 + read b pos
        pos := pos+1
        if x < 8388608 then
          x := x*92 + read b pos
          pos := pos+1
      out := out.push y
      states := states.set! i (Seven.Entropy.add s (norm k step y))
    result := result.push out
  return result
end Seven.Entropy

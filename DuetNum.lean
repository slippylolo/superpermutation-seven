namespace Seven.PositiveBridge.Second

structure Decoder where
  singles : Nat
  table : Array Nat

def digit (s : ByteArray) (n : Nat) := (s[n]?.getD 0).toNat-35

def next (x : Decoder) (s : ByteArray) (n : Nat) : Nat × Nat :=
  let a := digit s n
  if a < x.singles then (x.table[a]?.getD 0,n+1) else
  let b := digit s (n+1)
  if a < 80 then (x.table[x.singles+92*(a-x.singles)+b]?.getD 0,n+2) else
  let c := digit s (n+2)
  ((a-80)*8464+92*b+c,n+3)

def unpack (x : Decoder) (mask : Nat) (s : ByteArray) (n : Nat) : Array Nat := Id.run do
  let mut data := Array.emptyWithCapacity 720
  let mut pos := n
  for i in [:720] do
    if mask.testBit i then
      data := data.push 0
    else
      let (v,k) := next x s pos
      data := data.push v
      pos := k
  return data

def checkLines (lines : List (List Nat)) (m b unit : Nat) (vals : Array Nat) :=
  let p := fun i : Nat => vals[i]?.getD 0
  let many := fun (mask : Nat) (xs : List Nat) =>
    decide (1 < (xs.filter (mask.testBit ·)).length)
  lines.all fun xs =>
    let t := (xs.map (fun i => (p i : Int))).sum - (unit:Int)
    decide (t ≤ 0) || xs.all (fun i => decide (t ≤ p i)) ||
      many m xs || many b xs

def checkNum (lines : List (List Nat)) (m b unit count allow : Nat)
    (vals : Array Nat) :=
  let p := fun i : Nat => vals[i]?.getD 0
  ((List.range 720).all fun k => (!(m.testBit k || b.testBit k)) || p k == 0) &&
    decide ((unit:Int)*(120-(count:Int))+2*allow < ((List.range 720).map p).sum) &&
      checkLines lines m b unit vals

end Seven.PositiveBridge.Second

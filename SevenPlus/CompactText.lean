namespace CompactText

private def digit (b : ByteArray) (i : Nat) := (b[i]?.getD 35).toNat - 35

private def number (b : ByteArray) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => digit b i + 90 * number b (i+1) k

private structure Entry where
  code : Nat
  freq : Nat
  start : Nat
  deriving Inhabited

private def table (b : ByteArray) (pos width : Nat) : Array Entry := Id.run do
  let mut a := Array.emptyWithCapacity 24576
  for ctx in [:6] do
    let mut low := 0
    for k in [:width] do
      let f := number b (pos+2*(ctx*width+k)) 2
      let r := Entry.mk k f low
      for _ in [:min f (4096-low)] do
        a := a.push r
      low := low+f
  return a

private def column (b : ByteArray) (size : Nat) : ByteArray := Id.run do
  let count := min size (number b 8 4)
  let len := min 256 (number b 12 2)
  let mut mtf := Array.emptyWithCapacity len
  for i in [:len] do
    mtf := mtf.push (number b (14+2*i) 2).toUInt8
  let pos := 14+2*len
  let tab := table b pos (len+1)
  let start := pos+12*(len+1)
  let mut x := number b start 5
  let mut i := start+5
  let mut out := ByteArray.emptyWithCapacity size
  let mut ctx := 0
  let mut weight := 1
  for _ in [:count] do
    let r := tab[ctx*4096 + x%4096]?.getD default
    x := (x/4096)*r.freq + (x%4096 - r.start)
    if x < 16777216 then
      x := x*90 + digit b i
      i := i+1
      if x < 16777216 then
        x := x*90 + digit b i
        i := i+1
    let k := r.code
    ctx := min k 5
    if k < 2 then
      let a := mtf[0]?.getD 0
      for _ in [:min ((k+1)*weight) (size-out.size)] do
        out := out.push a
      weight := min size (2*weight)
    else
      let a := mtf[k-1]?.getD 0
      for j in [:k-1] do
        let t := k-1-j
        let prev := mtf[t-1]?.getD 0
        mtf := mtf.setIfInBounds t prev
      mtf := mtf.setIfInBounds 0 a
      out := out.push a
      weight := 1
  return out

private def invert (b : ByteArray) (origin : Nat) : ByteArray := Id.run do
  let mut slots := Array.replicate 256 0
  for i in [:b.size] do
    let k := (b[i]?.getD 0).toNat
    slots := slots.setIfInBounds k (slots[k]?.getD 0 + 1)
  let mut next := 0
  for k in [:256] do
    let n := slots[k]?.getD 0
    slots := slots.setIfInBounds k next
    next := next+n
  let mut order := Array.replicate b.size 0
  for i in [:b.size] do
    let k := (b[i]?.getD 0).toNat
    let j := slots[k]?.getD 0
    slots := slots.setIfInBounds k (j+1)
    order := order.setIfInBounds j (i*256+k)
  let mut out := ByteArray.emptyWithCapacity b.size
  let mut j := origin
  for _ in [:b.size] do
    let e := order[j]?.getD 0
    out := out.push (e%256).toUInt8
    j := e/256
  return out

def bytes (data : String) : ByteArray :=
  let b := data.toUTF8
  invert (column b (min 4000000 (number b 0 4))) (number b 4 4)

def decode (data : String) : String := (String.fromUTF8? (bytes data)).getD ""

def joined (pages : Array String) : String :=
  (String.fromUTF8? (pages.foldl (fun out s => out ++ bytes s) ByteArray.empty)).getD ""

end CompactText

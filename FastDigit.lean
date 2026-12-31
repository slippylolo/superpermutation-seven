import BitLanes
import SevenPlus.IndexData
namespace Seven.Digit
abbrev Ix := { i : USize // i.toNat < 720 }
abbrev Raw := Vector Int32 720
def ix (k : Nat) : Ix :=
  if h : k.toUSize.toNat < 720 then ⟨k.toUSize,h⟩ else ⟨0,by decide⟩
@[inline] def read (a : @& Raw) (i : Ix) := a.uget i.val i.property
@[inline] def write (a : Raw) (i : Ix) (v : Int32) : Raw :=
  ⟨a.toArray.uset i.val v (by simp [i.property]),by simp [Array.uset]⟩
structure Row where
  i0 : Ix
  i1 : Ix
  i2 : Ix
  i3 : Ix
  i4 : Ix
  i5 : Ix
  skip : Ix
structure State where
  raw : Raw
  shift : Int32
  high : Int32
@[inline] def update (out b : Int32) (part : Bool) (x : State) (r : @& Row) : State := Id.run do
  let mut a := x.raw
  let p0 := read a r.i0
  let p1 := read a r.i1
  let p2 := read a r.i2
  let p3 := read a r.i3
  let p4 := read a r.i4
  let p5 := read a r.i5
  let mut low := p0
  let mut j := r.i0
  if part then
    j := r.skip
    low := read a j
  else
    if p1 < low then
      low := p1
      j := r.i1
    if p2 < low then
      low := p2
      j := r.i2
    if p3 < low then
      low := p3
      j := r.i3
    if p4 < low then
      low := p4
      j := r.i4
    if p5 < low then
      low := p5
      j := r.i5
  let e := 5*x.shift-b + p0 + p1 + p2 + p3 + p4 + p5 - low
  if e ≤ 0 then return x
  let d := out.toInt64
  let v := ((e.toInt64*d*3+5*(d-5))/(10*(d-5))).toInt32
  let t := (v*5+out/2)/out
  if j.val != r.i0.val then a := write a r.i0 (p0-v)
  if j.val != r.i1.val then a := write a r.i1 (p1-v)
  if j.val != r.i2.val then a := write a r.i2 (p2-v)
  if j.val != r.i3.val then a := write a r.i3 (p3-v)
  if j.val != r.i4.val then a := write a r.i4 (p4-v)
  if j.val != r.i5.val then a := write a r.i5 (p5-v)
  return ⟨a,x.shift+t,max x.high e⟩



def rows := Array.ofFn fun j : Fin 840 =>
  let f i := ix (Seven.Index.cls (6*j.val+i))
  Row.mk (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 0)
def incidence : Array (Array Nat) := Id.run do
  let mut z := Array.replicate 720 #[]
  for i in [:5040] do
    z := z.modify (Seven.Index.cls i) (fun a => a.push (i/6))
  return z

structure Task where
  lines : Array (Bool × Row)
  pool : Array Ix
  total : Int64
  out : Int32
  seed : Raw

def boot (mask n : Nat) (x : Int32) : Task := Id.run do
  let fixed := BitLanes.table mask
  let mut lines := Array.emptyWithCapacity 840
  let mut hits := Array.emptyWithCapacity 840
  for r in rows do
    let z0 := fixed[r.i0.val.toNat]!
    let z1 := fixed[r.i1.val.toNat]!
    let z2 := fixed[r.i2.val.toNat]!
    let z3 := fixed[r.i3.val.toNat]!
    let z4 := fixed[r.i4.val.toNat]!
    let z5 := fixed[r.i5.val.toNat]!

    let n := z0.toNat + z1.toNat + z2.toNat + z3.toNat + z4.toNat + z5.toNat
    hits := hits.push (Int32.ofNat n)
    if n == 0 then
      lines := lines.push (false,r)
    if n == 1 then
      let j := if z0 then r.i0 else if z1 then r.i1 else if z2 then r.i2
        else if z3 then r.i3 else if z4 then r.i4 else r.i5
      lines := lines.push (true,{r with skip := j})
  let mut pool := Array.emptyWithCapacity 720
  let mut a : Raw := Vector.replicate 720 0
  for i in [:720] do
    if !fixed[i]! then
      let mut v : Int32 := 0
      let mut blocked := true
      for j in incidence[i]! do
        let h := hits[j]!
        if h ≤ 1 then blocked := false
        if h == 0 then v := v-800
        if h ≥ 2 then v := v+2200*(h-1)
      if blocked then v := v+25000
      pool := pool.push (ix i)
      a := write a (ix i) (100*v)
  let total := ((137-Int64.ofNat n)*100000+x.toInt64+820)*100
  return ⟨lines,pool,total,Int32.ofNat pool.size,a⟩

def center (t : Task) (a : Raw) : Int32 :=
  let z := t.pool.foldl (fun v j => v-(read a j).toInt64) t.total
  (z/t.out.toInt64).toInt32

@[inline] def clip (s : State) (i : Ix) :=
  let v := read s.raw i + s.shift
  let d := min (max 100000 v) 9500000 - v
  if d == 0 then s else
    {s with raw := write s.raw i (read s.raw i + d), high := max s.high (max d (-d))}

def project (t : Task) (a : Raw) : State := Id.run do
  let mut s := State.mk a (center t a) 0
  for _ in [:64] do
    let r := t.lines.foldl (fun w e=>update t.out 9997600 e.1 w e.2) {s with high := 0}
    let r := t.pool.foldl clip r
    s := {r with shift := center t r.raw}
    if r.high ≤ 1200 then break
  return s

@[inline] def point (s : State) (i : Ix) : Int32 :=
  (read s.raw i + s.shift)/100

def prices (mask n : Nat) (x step levels : Int32) (digits : Array UInt8) : Array Nat := Id.run do
  let t := boot mask n x
  let s := project t t.seed
  let mut a : Raw := Vector.replicate 720 0
  let mut j := 0
  for i in t.pool do
    let k := 2*Int32.ofNat (digits[j]?.getD 0).toNat - (levels-1)
    let p := point s i + k*step/2
    a := write a i (100*p)
    j := j+1
  let s := project t a
  let mut p := Array.replicate 720 0
  for i in t.pool do
    p := p.setIfInBounds i.val.toNat (point s i).toInt.toNat
  return p

end Seven.Digit

namespace Seven.Digit
def unpack (groups count bytes alphabet : Nat) (a : ByteArray) (start : Nat := 0) : Array UInt8 := Id.run do
  let mut d := #[]
  for g in [:groups] do
    let mut value := 0
    for j in [:bytes] do
      value := value*256 + (a[start+g*bytes+j]?.getD 0).toNat
    for _ in [:count] do
      d := d.push (value % alphabet).toUInt8
      value := value / alphabet
  return d
end Seven.Digit

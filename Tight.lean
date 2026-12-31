import SevenPlus.FrontTrace

namespace Seven.Tight
open EndNames EndCost

structure Arc where
  z : Nat
  idx : Nat
  width : Nat
  next : Nat
  mask : Nat

def arc (z : Nat) : Arc := ⟨z,z/6,z%6+1,Front.exitNode z,occupiedBy z⟩
def arcs := build 30240 arc
abbrev Menu := List (List Arc)

def pack (xs : List Nat) : Menu :=
  ((xs.map (· / 6)).eraseDups).map fun v =>
    ((xs.filter (fun z => z/6 == v)).mergeSort (fun z y => decide (y ≤ z))).map arcs.read

def starts : Menu :=
  (List.range 5040).map fun v => ((List.range 6).reverse.map fun k => arcs.read (6*v+k))
def choices : Memo Menu := build 10080 (fun n => pack (Front.light.read n))

def fixed : Pattern → Nat
  | [] => 0
  | r::rs => (arcs.read (number r)).mask ||| fixed rs

structure Six where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

@[always_inline] def Six.read (a : Six) (z : Nat) :=
 if z == 6 then a.f else
 if z == 5 then a.e else
 if z == 4 then a.d else
 if z == 3 then a.c else
 if z == 2 then a.b else a.a

def vector (v : Nat) : Six :=
 let w := Index.turn v
 let x := Index.turn w
 let y := Index.turn x
 let z := Index.turn y
 let k := Index.turn z
 let i := LongScan.forwardClasses
 ⟨i v,i w,i x,i y,i z,i k⟩
def vectors := build 5040 vector

@[always_inline] def read (m : Memo α) (j : Nat) := if h : j < m.data.size then m.data[j] else m.other j

def amounts (p : Memo Nat) (v : Six) : Six :=
 let a := read p v.a
 let b := a+read p v.b
 let c := b+read p v.c
 let d := c+read p v.d
 let e := d+read p v.e
 let f := e+read p v.f
 ⟨a,b,c,d,e,f⟩

def dues (d : Code) :=
 let p := build 720 d.c.p
 build 5040 (fun v => amounts p (read vectors v))

end Seven.Tight

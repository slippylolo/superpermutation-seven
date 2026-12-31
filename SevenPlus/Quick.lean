import SevenPlus.WholeGate
namespace Seven.Quick
open WholeGate

def classes := Array.ofFn fun i : Fin 5040 => Index.cls i
@[inline] def klass (i : Nat) : Nat := if h : i < classes.size then classes[i] else Index.cls i

structure Five where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def five (v : Nat) : Five :=
  ⟨Index.next v 0,Index.next v 1,Index.next v 2,Index.next v 3,Index.next v 4⟩
def edges := Array.ofFn fun i : Fin 5040 => five i
@[inline] def targets (i : Nat) := if h : i < edges.size then edges[i] else five i

abbrev Grid := Array (Array Fast.Info)
def populate (c : Code) : Grid := Sole.grid 7 (Fast.reference klass c.p)
@[inline] def atRow (c : Code) (g : Grid) (v k : Nat) : Fast.Info :=
  if h : v < g.size then
    if j : k < g[v].size then g[v][k] else c.ordinary.get v k
  else c.ordinary.get v k

def go (c : Code) (g : Grid) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_ => false
  | _+1,_,_,_,0 => true
  | n+1,v,used,gas,k+1 =>
    let r := atRow c g v (k+1)
    if gas+r.pay ≤ c.unit then true else
    let step :=
      if !r.distinct || used &&& r.mask != 0 then true else
      let z := gas+r.pay-c.unit
      if z > c.cap then false else
      let u := used ||| r.mask
      let t := targets r.last
      go c g n t.a u z 6 && go c g n t.b u z 6 && go c g n t.c u z 6 &&
      go c g n t.d u z 6 && go c g n t.e u z 6
    step && go c g n v used gas k

def payable (c : Code) : Bool :=
  let g := populate c
  decide (c.cap ≤ c.unit) &&
  (List.range 720).all (fun i => (c.p i == 0) == c.mask.testBit i) &&
  (List.range 840).all (c.lineTest {c.ordinary with get := atRow c g}) &&
  (List.range 5040).all (fun v => go c g 720 v 0 0 6)

end Seven.Quick

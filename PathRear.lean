import SevenPlus.SwiftArms
import SevenPlus.Sprint
namespace Seven.Rear
open Sprint WholeGate Slab LongScan
open SwiftArms (Stop)

def raw := Fast.reference backwardClasses (fun _ => 1)
def geom := Sole.grid 7 raw
def original := Sole.read geom raw

def limit (mask v : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if mask &&& (original v (k+1)).mask = 0 then k+1 else limit mask v k

def address (mask v : Nat) := key v (limit mask v 6)

def node (v k : Nat) :=
  let r := original v k
  let t := Quick.targets r.last
  let dst := address r.mask
  Node.mk (pack r.mask) (dst t.a) (dst t.b) (dst t.c) (dst t.d) (dst t.e)

def graph := grid node

def tolls (c : Code) :=
  Sprint.grid fun v k =>
    let r := (table c true).get v k
    if k=0 ∨ c.mask &&& r.mask ≠ 0 then -(c.unit:Int)-1
    else (r.pay:Int)-c.unit

@[inline] def value (ps : @& Array Int) (i : Nat) : Int := if h : i<ps.size then ps[i] else 0

@[inline] def beyond (ps : @& Array Int) (j : @& Sprint.Node) :=
  max 0 (max (max (max (max (value ps j.a) (value ps j.b)) (value ps j.c)) (value ps j.d)) (value ps j.e))

@[inline] def step (u m : Int) (fees ps : @& Array Int) (i : Nat) :=
  if i%7=0 then -u-1 else
  let z := value fees i
  let small := value ps (i-1)
  if z < -u ∨ z+m ≤ small then small
  else if h : i<graph.size then min m (max small (z+beyond ps graph[i])) else m

def solve (u m : Int) (fees : Array Int) (iters : Nat) : Array Int := Id.run do
  let mut a := Array.replicate 35280 m
  for _ in [:iters] do
    for i in [:35280] do
      let v := step u m fees a i
      a := a.setIfInBounds i v
  return a

def certify (u m : Int) (fees a : Array Int) :=
  (List.range 35280).all fun i =>
    decide (value a i ≤ m ∧ step u m fees a i ≤ value a i)

def ranges := graph.toList.all (fun j =>
  decide (j.a<35280 ∧ j.b<35280 ∧ j.c<35280 ∧ j.d<35280 ∧ j.e<35280))

abbrev validated (c : Code) (gate : Array Int) :=
  ranges && certify c.unit c.cap (tolls c) gate

structure Engine where
  u : Int
  need : Int
  fees : Array Int
  gate : Array Int
  stop : Stop
  base : Int

def traceRear (f : @& Engine) (fuel i : @& Nat) (u : @& Bits) (gap x : @& Int) (n : @& Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel+1 =>
    if h : i<graph.size then
      if value f.gate i < gap then true
      else
        let k := i%7
        let dx := x + (4*(k:Int)-21)
        if k=0 ∨ dx< -2856 then true
        else
          let t := graph[i]
          let z := value f.fees i
          let ok :=
            if dx>0 || z < -f.u || overlap u t.mark then true
            else
              let diff := gap-z
              let seen := Slab.join u t.mark
              (dx < f.base || diff>0 || f.stop seen (f.need-diff) dx (n+1) 0) &&
              (n+1≥136 ||
                ((value f.gate t.a<diff || traceRear f fuel t.a seen diff dx (n+1)) &&
                 (value f.gate t.b<diff || traceRear f fuel t.b seen diff dx (n+1)) &&
                 (value f.gate t.c<diff || traceRear f fuel t.c seen diff dx (n+1)) &&
                 (value f.gate t.d<diff || traceRear f fuel t.d seen diff dx (n+1)) &&
                 (value f.gate t.e<diff || traceRear f fuel t.e seen diff dx (n+1))))
          ok && (value f.gate (i-1)<gap || traceRear f fuel (i-1) u gap x n)
    else false

def run (f : Engine) (u : Bits) (s : Int) (n : Nat) :=
  (s<f.need || f.stop u s 0 n 0) &&
    (136≤n || Fast.all5 fun j => traceRear f 1000
      (key (Index.next (Index.reverse 0) j) 6) u (f.need-s) 0 n)
end Seven.Rear

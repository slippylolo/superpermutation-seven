import SevenPlus.SwiftArms
import SevenPlus.Sprint
namespace Seven.Bell
open Sprint WholeGate Slab LongScan
open SwiftArms (Stop)

def tolls (c : Code) :=
  let p := (build (fun i => c.p (Quick.klass i))).read
  Sprint.grid fun v k =>
    if k=0 ∨ c.mask &&& (original v k).mask ≠ 0 then -(c.unit:Int)-1
    else (payments p v k:Int)-c.unit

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

def traceFront (f : @& Engine) (fuel i : @& Nat) (u : @& Bits) (gap x : @& Int) (n : @& Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel+1 =>
    if h : i<graph.size then
      if value f.gate i < gap then true
      else
        let k := i%7
        let dx := x + (4*(k:Int)-21)
        if k=0 ∨ dx≤0 then true
        else
          let t := graph[i]
          let z := value f.fees i
          let ok :=
            if z < -f.u || overlap u t.mark then true
            else
              let diff := gap-z
              let seen := Slab.join u t.mark
              (dx < f.base || diff>0 || f.stop seen (f.need-diff) dx (n+1) 0) &&
              (n+1≥136 ||
                ((value f.gate t.a<diff || traceFront f fuel t.a seen diff dx (n+1)) &&
                 (value f.gate t.b<diff || traceFront f fuel t.b seen diff dx (n+1)) &&
                 (value f.gate t.c<diff || traceFront f fuel t.c seen diff dx (n+1)) &&
                 (value f.gate t.d<diff || traceFront f fuel t.d seen diff dx (n+1)) &&
                 (value f.gate t.e<diff || traceFront f fuel t.e seen diff dx (n+1))))
          ok && (value f.gate (i-1)<gap || traceFront f fuel (i-1) u gap x n)
    else false

def run (f : Engine) (v u : Nat) (x : Int) (n : Nat) :=
  (0<f.need || f.stop (pack u) 0 x n 0) &&
   (136≤n || Fast.all5 fun j => traceFront f 1000 (key (Index.next v j) 6) (pack u) f.need x n)

end Seven.Bell

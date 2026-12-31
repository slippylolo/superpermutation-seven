import QuickNear
namespace Seven.LowLoss.Near
open Slab Sprint
def encoded (r : Charge) : Nat := (8*r.pay+r.zeros)
@[inline] def hollow (xs : @& List Unit) (a : @& Array Nat) (u gas : Nat) (i : Nat) :=
  !xs.isEmpty && if h:i<a.size then gas+(a[i] >>> 3) ≤ u || (a[i] &&& 7)==7 else false

def burn (a : @& Search) (tbl : @& Array Nat) (u : Nat) (first : Nat)
    (fuel : @& List Unit) (depth count i : Nat) (seen : @& Bits) (zeros gas : Nat) : Bool :=
  match fuel with
  | [] => false
  | _::xs =>
    if h : i < tbl.size then
      let r := tbl[i]
      let y := gas+(r >>> 3)
      if y ≤ u || ((r &&& 7)) == 7 then true else
      if j : i < graph.size then
        let t := graph[i]
        let z := zeros+((r &&& 7))
        let go := if z>1 then true else if overlap seen t.mark then true else
          let q := y-u
          let s := join seen t.mark
          let n := depth+1
          let b := count+(i%7)
          (n<2 || !returns first t || a.accept s (n+1) b q) &&
          (n == a.stop || ((hollow xs tbl u q t.a || burn a tbl u first xs n b t.a s z q) && (hollow xs tbl u q t.b || burn a tbl u first xs n b t.b s z q) &&
            (hollow xs tbl u q t.c || burn a tbl u first xs n b t.c s z q) && (hollow xs tbl u q t.d || burn a tbl u first xs n b t.d s z q) &&
            (hollow xs tbl u q t.e || burn a tbl u first xs n b t.e s z q)))
        go && (hollow xs tbl u gas (i-1) || burn a tbl u first xs depth count (i-1) seen zeros gas)
      else false
    else false

@[inline] def fillCode (c : WholeGate.Code) (base : Nat) (idx : Nat) (xs : Array Nat) :=
  let l := Bell.arcs.read idx
  let a := weigh c l.a
  let b := add a (weigh c l.b)
  let d := add b (weigh c l.c)
  let e := add d (weigh c l.d)
  let f := add e (weigh c l.e)
  let g := add f (weigh c l.f)
  ((((((xs.push base).push (encoded a)).push (encoded b)).push (encoded d)).push (encoded e)).push (encoded f)).push (encoded g)

def gatherCode (c : WholeGate.Code) (base : Nat) (xs : Array Nat) (start : Nat) : Nat → Array Nat
  | 0 => xs
  | n+1 => gatherCode c base (fillCode c base start xs) (start+1) n

def codedGrid (c : WholeGate.Code) (base : Nat) :=
  gatherCode c base (Array.emptyWithCapacity 35280) 0 5040

def testPacked (c : WholeGate.Code) (stop : Nat) (accept : Bits → Nat → Nat → Nat → Bool) :=
  let ps := codedGrid c 7
  let engine := Search.mk #[] c.unit accept stop
  (List.range 5040).all (fun v => burn engine ps c.unit (key v 0)
    (List.replicate 720 ()) 0 0 (key v 6) (pack 0) 0 1)
end Seven.LowLoss.Near

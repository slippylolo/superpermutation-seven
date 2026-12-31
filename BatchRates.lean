import PathBell
namespace Seven.Bell
open LongScan

structure Arc where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

def arc (v : Nat) : Arc :=
  let a := v
  let b := Index.turn a
  let c := Index.turn b
  let d := Index.turn c
  let e := Index.turn d
  let f := Index.turn e
  ⟨Quick.klass a,Quick.klass b,Quick.klass c,Quick.klass d,Quick.klass e,Quick.klass f⟩

def arcs := build arc

def fee (c : WholeGate.Code) (i : Nat) : Int :=
  if c.mask &&& Fast.bit i = 0 then c.p i else -1

def park (f : Nat → Int) : Memo Int := ⟨Array.ofFn (fun i : Fin 720 => f i), f⟩

@[inline] def combine (x y : Int) := if x<0 ∨ y<0 then -1 else x+y

@[inline] def emit (p : Memo Int) (u : Int) (idx : Nat) (xs : Array Int) :=
  let l := arcs.read idx
  let a := p.read l.a
  let b := combine a (p.read l.b)
  let c := combine b (p.read l.c)
  let d := combine c (p.read l.d)
  let e := combine d (p.read l.e)
  let f := combine e (p.read l.f)
  ((((((xs.push (-u-1)).push (a-u)).push (b-u)).push (c-u)).push (d-u)).push (e-u)).push (f-u)

def schedule (p : Memo Int) (u : Int) : Nat → Array Int
  | 0 => Array.emptyWithCapacity 35280
  | k+1 => emit p u k (schedule p u k)

def gather (p : Memo Int) (u : Int) (xs : Array Int) (start : Nat) : Nat → Array Int
  | 0 => xs
  | n+1 => gather p u (emit p u start xs) (start+1) n

def fastTolls (c : WholeGate.Code) :=
  gather (park (fee c)) c.unit (Array.emptyWithCapacity 35280) 0 5040
end Seven.Bell

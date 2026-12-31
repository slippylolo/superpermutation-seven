import Std

namespace Fast

abbrev Row := Nat × Nat

structure Info where
  mask : Nat
  pay : Nat
  last : Nat
  distinct : Bool

structure Table where
  unit : Nat
  m : Nat
  next : Nat → Nat → Nat
  get : Nat → Nat → Info

def allow (mode d k : Nat) : Bool :=
  if mode = 0 then true
  else if mode = 1 then decide (3*k ≤ d+16)
  else decide (16 < d + 3*k)

def height (mode d k : Nat) : Nat :=
  if mode = 0 then 0
  else if mode = 1 then d+16-3*k
  else d+3*k-16

def finish (mode d : Nat) : Bool :=
  if mode = 2 then decide (16 ≤ d) else true

abbrev Search := Nat → Nat → Nat → Nat → Bool

def all5 (go : Nat → Bool) : Bool :=
  go 0 && go 1 && go 2 && go 3 && go 4

def step (t : Table) (mode : Nat) (f : Search)
    (_v used gas d k : Nat) (r : Info) : Bool :=
  if !r.distinct || (used &&& r.mask != 0) || !(allow mode d k) then true
  else
    let z := gas + r.pay - t.unit
    let h := height mode d k
    if finish mode h && decide (z > t.m) then false
    else all5 (fun i => f (t.next r.last i) (used ||| r.mask) z h)

def sizes (t : Table) (mode : Nat) (f : Search)
    (v used gas d : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    let r := t.get v (k+1)
    if gas + r.pay ≤ t.unit then true
    else step t mode f v used gas d (k+1) r &&
      sizes t mode f v used gas d k

def scan (t : Table) (mode : Nat) : Nat → Search
  | 0 => fun _ _ _ _ => false
  | n+1 => fun v used gas d => sizes t mode (scan t mode n) v used gas d 6

end Fast

import ZipWind
namespace Seven.PositiveBridge.High.Zip
open Slab
abbrev Job := Unit → Bool
abbrev Frontier := Nat → Bool → Bits → Nat → Nat → Nat → Path → List Job

def level (flag : Bool) (r : Spot) (cap : Nat) (next : Frontier) (seen : Bits)
    (n m top k : Nat) (p : Path) :=
  let mx := if flag then min top cap else top
  if overlap seen r.mark || (flag && decide (mx≤n)) then [] else
    r.out.flatMap fun a => next a.next a.ready (join seen r.mark) (n+1) (m+k) mx (r.row::p)

def branch (flag : Bool) (offer : Offer) (num den : Nat) (next : Frontier) : Frontier :=
  fun v b seen n m top p =>
    if !stop offer v b n m p then [fun _ => false] else
    (List.range 7).flatMap fun k =>
      if k=0 ∨ (k=6 ∧ b=false) ∨ den*(m+k)<num*(n+1) then [] else
        level flag (node v k) (Flux.ceiling (n+1) (m+k)) next seen n m top k p

def breadth (flag : Bool) (bank : Array (Array Nat)) (offer : Offer)
    (num den : Nat) : Nat → Nat → Frontier
  | 0,i => fun v b h n m top p => [fun _ => breeze flag bank offer num den i v b h n m top p]
  | _+1,0 => fun v b _ n m _ p => [fun _ => stop offer v b n m p]
  | fuel+1,i+1 => branch flag offer num den (breadth flag bank offer num den fuel i)
def layers (depth : Nat) := if depth < 50 then 12 else 24

def jobs (bounded : Bool) (offer : Offer) (num den depth top : Nat) :=
  breadth bounded (horizon num den 9) offer num den (layers depth) depth 0 true (pack 0) 0 0 top []

def scatter (js : List Job) := (js.map (fun f => Task.spawn f)).all (fun t => t.get)

def splitTry (bounded : Bool) (offer : Offer) (num den depth top : Nat) :=
  scatter (jobs bounded offer num den depth top)
end Seven.PositiveBridge.High.Zip

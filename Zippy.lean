import FluxGate
import SevenPlus.Slab
namespace Seven.PositiveBridge.High.Zip
open Slab
structure Move where
  next : Nat
  ready : Bool
structure Spot where
  mark : Bits
  out : List Move
  row : Fast.Row

def data (t : Fast.Table) (v k : Nat) : Spot :=
  let w := (t.get v k).last
  ⟨pack (reserved t v k),((List.range 5).filter (fun j => k != 6 || lock w j)).map
    (fun j => ⟨t.next w j,lock w j⟩), (v,k)⟩

def entries := data (Sole.stored plain)
def graph := Sole.grid 7 entries
@[inline] def node (v k : Nat) := Sole.read graph entries v k

abbrev Go := Nat → Bool → Bits → Nat → Nat → Nat → Path → Bool
@[always_inline] def take (bounded : Bool) (go : Go) (v k : Nat) (seen : @& Bits) (n m top : Nat)
    (pre : @& Path) :=
    let r:=node v k
    if overlap seen r.mark then true else
    let mx:= if bounded then min top (Flux.ceiling (n+1) (m+k)) else top
    if bounded && decide (mx≤n) then true else
    let trail:=r.row::pre
    let new:=join seen r.mark
    r.out.all fun a=>go a.next a.ready new (n+1) (m+k) mx trail

@[always_inline] def loop (bounded : Bool) (go : Go) (num den : Nat) (v : Nat) (a : Bool)
    (seen : @& Bits) (n m top : Nat) (pre : @& Path) :=
  let s:=num*(n+1)
  let f:=fun k=>take bounded go v k seen n m top pre
  decide (s>den*(m+6)) || ((!a || f 6) &&
  (decide (s>den*(m+5)) || (f 5 &&
  (decide (s>den*(m+4)) || (f 4 &&
  (decide (s>den*(m+3)) || (f 3 &&
  (decide (s>den*(m+2)) || (f 2 &&
  (decide (s>den*(m+1)) || f 1))))))))))

def run (bounded : Bool) (offer : Offer) (num den : Nat) : Nat → Go
  | 0,v,b,_,n,m,_,pre => stop offer v b n m pre
  | i+1,v,b,h,n,m,top,pre =>
    stop offer v b n m pre &&
      ((bounded && decide (top≤n)) || loop bounded (run bounded offer num den i) num den v b h n m top pre)
end Seven.PositiveBridge.High.Zip

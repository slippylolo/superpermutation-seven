import Breaker
import Recoil
namespace Seven.Ripple
open Turbo Breaker
def scale (b : Bool) := EndCost.build 10080 fun v=> layout (Tight.read (ReverseArm.choices b) v)
def heavy := scale true
def light := scale false
def choices (b : Bool) := if b then heavy else light

@[specialize] def down1 (go : Recoil.Action) (p : @& Turbo.Rates) (g : @& Item) (s : Nat) (u : Board) : Board :=
    let y := Recoil.cash p 1
    if y < s then Turbo.change u g.cls 1 false else
    let z := go (g.pick.read 1) 1 y u
    if z[1024] then z else Turbo.shrink z g.cls 1
@[specialize] def down2 (go : Recoil.Action) (p : @& Turbo.Rates) (g : @& Item) (s : Nat) (u : Board) : Board :=
    let y := Recoil.cash p 2
    if y < s then Turbo.change u g.cls 2 false else
    let z := go (g.pick.read 2) 2 y u
    if z[1024] then z else down1 go p g s (Turbo.shrink z g.cls 2)
@[specialize] def down3 (go : Recoil.Action) (p : @& Turbo.Rates) (g : @& Item) (s : Nat) (u : Board) : Board :=
    let y := Recoil.cash p 3
    if y < s then Turbo.change u g.cls 3 false else
    let z := go (g.pick.read 3) 3 y u
    if z[1024] then z else down2 go p g s (Turbo.shrink z g.cls 3)
@[specialize] def down4 (go : Recoil.Action) (p : @& Turbo.Rates) (g : @& Item) (s : Nat) (u : Board) : Board :=
    let y := Recoil.cash p 4
    if y < s then Turbo.change u g.cls 4 false else
    let z := go (g.pick.read 4) 4 y u
    if z[1024] then z else down3 go p g s (Turbo.shrink z g.cls 4)
@[specialize] def down5 (go : Recoil.Action) (p : @& Turbo.Rates) (g : @& Item) (s : Nat) (u : Board) : Board :=
    let y := Recoil.cash p 5
    if y < s then Turbo.change u g.cls 5 false else
    let z := go (g.pick.read 5) 5 y u
    if z[1024] then z else down4 go p g s (Turbo.shrink z g.cls 5)
@[specialize] def down6 (go : Recoil.Action) (p : @& Turbo.Rates) (g : @& Item) (s : Nat) (u : Board) : Board :=
    let y := Recoil.cash p 6
    if y < s then Turbo.change u g.cls 6 false else
    let z := go (g.pick.read 6) 6 y u
    if z[1024] then z else down5 go p g s (Turbo.shrink z g.cls 6)
@[specialize] def down (go : Recoil.Action) (p : @& Turbo.Rates) (g : @& Item) (s k : Nat) (u : Board) : Board :=
  if k=6 then down6 go p g s u else
  if k=5 then down5 go p g s u else
  if k=4 then down4 go p g s u else
  if k=3 then down3 go p g s u else
  if k=2 then down2 go p g s u else
  if k=1 then down1 go p g s u else
  u
@[specialize] def scan (t : @& Recoil.Book) (go : Recoil.Action) (u : Board) (w s : Nat) : (xs : @& Breaker.Nav) → Board
 | .done => u
 | .fail => u.set 1024 true
 | .more g gs =>
   let p := t.table.dues.uget g.idx.val g.idx.property
   if p.f.toNat≥1000000 then u.set 1024 true else
   if p.f.toNat<s then scan t go u w s gs else
   let k := min w (span g u)
   if k=0 || Recoil.cash p k<s then scan t go u w s gs else
   let a := down go p g s k (change u g.cls k true)
   if a[1024] then a else scan t go a w s gs

open Recoil EndCost EndNames in
@[specialize] def side (t : @& Recoil.Book) (limit : Nat) (b : Bool) (go : Walk)
     (v : Nat) (u : Turbo.Board) (n l s : Nat) : Turbo.Board :=
 let cost := n + (if b then 2 else 1)
 if limit<cost || (b && s≤t.unit) then u else
 let e := l+(if b then 52 else 26)
 let base := if b then 2*t.unit else t.unit
 Ripple.scan t (Recoil.next go base cost e s) u (if e<30 then 5 else 6) (base+1-s)
    (Tight.read (Ripple.choices b) v)

open Recoil in
def walk (t : @& Recoil.Book) (limit total : Nat) : Nat → Walk
 | 0,_,u,n,l,s => if Recoil.good t total n l s then u else u.set 1024 true
 | k+1,v,u,n,l,s =>
   if Recoil.good t total n l s then
     let a := side t limit false (walk t limit total k) v u n l s
     if a[1024] then a else side t limit true (walk t limit total k) v a n l s
   else u.set 1024 true

open Recoil EndCost EndNames in
def testBack (d : Code) (u : Turbo.Board) (t : @& Recoil.Book) :=
 let a := t.cap+d.c.score
 !(walk t (137-d.cost) a 137 (EndCost.first d.label) u 0 0 a)[1024]
end Seven.Ripple

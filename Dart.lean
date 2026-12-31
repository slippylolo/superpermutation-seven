import Dash
namespace Seven.Dart
open Turbo Breaker
inductive Pack where
 | two (a b : Item)
 | five (a b c d e : Item)
 | other (xs : Breaker.Nav)
def pack : Breaker.Nav → Pack
 | .more a (.more b .done) =>
   if a.w=6 ∧ b.w=4 then .two a b else .other (.more a (.more b .done))
 | .more a (.more b (.more c (.more d (.more e .done)))) =>
   if a.w=4 ∧ b.w=5 ∧ c.w=6 ∧ d.w=6 ∧ e.w=4 then .five a b c d e else
   .other (.more a (.more b (.more c (.more d (.more e .done)))))
 | xs => .other xs

def small := EndCost.build 10080 fun i => pack (Tight.read (Breaker.choices false) i)

@[always_inline] def probe4 (t : @& Fleet.Book) (go : Fleet.Action) (u : Board) (s : Nat) (g : @& Item) : Board :=
 let p := t.table.dues.uget g.idx.val g.idx.property
 if p.f.toNat≥1000000 then u.set 1024 true else
 if p.hi.toNat<s then u else
 if u[g.a.index.val] then u else
 if u[g.b.index.val] then
   if Fleet.cash p 1<s then u else Breaker.down1 go p g s (Turbo.change u g.cls 1 true)
 else
 if u[g.c.index.val] then
   if Fleet.cash p 2<s then u else Breaker.down2 go p g s (Turbo.change u g.cls 2 true)
 else
 if u[g.d.index.val] then
   if Fleet.cash p 3<s then u else Breaker.down3 go p g s (Turbo.change u g.cls 3 true)
 else
 if Fleet.cash p 4<s then u else Breaker.down4 go p g s (Turbo.change u g.cls 4 true)

@[always_inline] def probe5 (t : @& Fleet.Book) (go : Fleet.Action) (u : Board) (s : Nat) (g : @& Item) : Board :=
 let p := t.table.dues.uget g.idx.val g.idx.property
 if p.f.toNat≥1000000 then u.set 1024 true else
 if p.hi.toNat<s then u else
 if u[g.a.index.val] then u else
 if u[g.b.index.val] then
   if Fleet.cash p 1<s then u else Breaker.down1 go p g s (Turbo.change u g.cls 1 true)
 else
 if u[g.c.index.val] then
   if Fleet.cash p 2<s then u else Breaker.down2 go p g s (Turbo.change u g.cls 2 true)
 else
 if u[g.d.index.val] then
   if Fleet.cash p 3<s then u else Breaker.down3 go p g s (Turbo.change u g.cls 3 true)
 else
 if u[g.e.index.val] || u[g.f.index.val] then
   if Fleet.cash p 4<s then u else Breaker.down4 go p g s (Turbo.change u g.cls 4 true)
 else
 if Fleet.cash p 5<s then u else Breaker.down5 go p g s (Turbo.change u g.cls 5 true)

@[always_inline] def probe6 (t : @& Fleet.Book) (go : Fleet.Action) (u : Board) (s : Nat) (g : @& Item) : Board :=
 let p := t.table.dues.uget g.idx.val g.idx.property
 if p.f.toNat≥1000000 then u.set 1024 true else
 if p.hi.toNat<s then u else
 if u[g.a.index.val] then u else
 if u[g.b.index.val] then
   if Fleet.cash p 1<s then u else Breaker.down1 go p g s (Turbo.change u g.cls 1 true)
 else
 if u[g.c.index.val] then
   if Fleet.cash p 2<s then u else Breaker.down2 go p g s (Turbo.change u g.cls 2 true)
 else
 if u[g.d.index.val] then
   if Fleet.cash p 3<s then u else Breaker.down3 go p g s (Turbo.change u g.cls 3 true)
 else
 if u[g.e.index.val] || u[g.f.index.val] then
   if Fleet.cash p 4<s then u else Breaker.down4 go p g s (Turbo.change u g.cls 4 true)
 else
 if Fleet.cash p 6<s then u else Breaker.down6 go p g s (Turbo.change u g.cls 6 true)

@[specialize] def check (t : @& Fleet.Book) (go : Fleet.Action) (u : Board) (s : Nat) : (p : @& Pack) → Board
 | .other xs => Breaker.scan t go u s xs
 | .two a b =>
   let u := probe6 t go u s a
   if u[1024] then u else
   let u := probe4 t go u s b
   u
 | .five a b c d e =>
   let u := probe4 t go u s a
   if u[1024] then u else
   let u := probe5 t go u s b
   if u[1024] then u else
   let u := probe6 t go u s c
   if u[1024] then u else
   let u := probe6 t go u s d
   if u[1024] then u else
   let u := probe4 t go u s e
   u

@[always_inline] def applyTo (t : @& Fleet.Book) (go : Fleet.Action) (u : Board) (s : Nat) (b : Bool) (v : Nat) :=
 if b || u[1024] then Breaker.go t go u s b v else check t go u s (Tight.read small v)
open EndNames EndCost DTable

open Dash (Walk next valid)
@[specialize] def side (t : @& Fleet.Book) (b : Bool) (go : Walk) (old : MarchFast.Walk) (v : Nat) (u : Board)
    (s D n f : UInt32) : Board :=
 let extra := if b then t.unit.toUInt32 else 0
 if s≤extra ∨ (b=true ∧ D≤26) then u else
 let fee := t.unit.toUInt32+extra
 applyTo t (next go old s fee D (if b then 52 else 26) (n+(if b then 2 else 1)) f)
    u (if fee<s then 0 else (1+fee-s).toNat) b v

def walk (t : @& Fleet.Book) (bonus : UInt32) : Nat → Walk
 | 0,_,u,s,D,n,f => if valid t.cap.toUInt32 bonus n f s D then u else u.set 1024 true
 | k+1,v,u,s,D,n,f =>
   if valid t.cap.toUInt32 bonus n f s D then
     let a := side t false (walk t bonus k) (MarchFast.walk t bonus.toNat k) v u s D n f
     if a[1024] then a else side t true (walk t bonus k) (MarchFast.walk t bonus.toNat k) v a s D n f
   else u.set 1024 true

def testFront (d : Code) (u : Board) (t : @& Fleet.Book) (bonus : Nat) :=
 let D := d.ceiling+d.offset
 let s := ((t.cap:Int)-d.x).toNat
 let f := count d.label
 decide (d.c.excess=0 ∧ 0≤D ∧ D≤1000000 ∧ t.cap≤1000000 ∧ bonus≤1000000 ∧
    t.unit≤1000000 ∧ d.cost≤137 ∧ f≤137 ∧ s≤1000000) &&
 !(walk t bonus.toUInt32 137 (Front.finalNode d.label) u s.toUInt32
        D.toNat.toUInt32 d.cost.toUInt32 f.toUInt32)[1024]
end Seven.Dart

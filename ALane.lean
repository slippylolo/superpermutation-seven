import ARoute
namespace Seven.ALane
open Turbo EndNames ARoute
abbrev Step := Phase → Nav → Board → UInt32 → Board

@[always_inline] def hop (go : Step) (m : Hint) (p : @& Rates) (k : Nat) (u : Board) (s : UInt32) :=
  let r := after m k
  if r = .stop then u else go r (next p k) u s

@[specialize] def down1 (unit cap : UInt32) (go : Step) (p : @& Rates) (s : UInt32) (u : Board) (m : Hint) : Board :=
    let y := s + p.a
    if y ≤ unit then change u p.cls 1 false else
    if y-unit > cap then u.set 1024 true else
    let z := hop go m p 1 u (y-unit)
    if z[1024] then z else shrink z p.cls 1

@[specialize] def down2 (unit cap : UInt32) (go : Step) (p : @& Rates) (s : UInt32) (u : Board) (m : Hint) : Board :=
    let y := s + p.b
    if y ≤ unit then change u p.cls 2 false else
    if y-unit > cap then u.set 1024 true else
    let z := hop go m p 2 u (y-unit)
    if z[1024] then z else down1 unit cap go p s (shrink z p.cls 2) m

@[specialize] def down3 (unit cap : UInt32) (go : Step) (p : @& Rates) (s : UInt32) (u : Board) (m : Hint) : Board :=
    let y := s + p.c
    if y ≤ unit then change u p.cls 3 false else
    if y-unit > cap then u.set 1024 true else
    let z := hop go m p 3 u (y-unit)
    if z[1024] then z else down2 unit cap go p s (shrink z p.cls 3) m

@[specialize] def down4 (unit cap : UInt32) (go : Step) (p : @& Rates) (s : UInt32) (u : Board) (m : Hint) : Board :=
    let y := s + p.d
    if y ≤ unit then change u p.cls 4 false else
    if y-unit > cap then u.set 1024 true else
    let z := hop go m p 4 u (y-unit)
    if z[1024] then z else down3 unit cap go p s (shrink z p.cls 4) m

@[specialize] def down5 (unit cap : UInt32) (go : Step) (p : @& Rates) (s : UInt32) (u : Board) (m : Hint) : Board :=
    let y := s + p.e
    if y ≤ unit then change u p.cls 5 false else
    if y-unit > cap then u.set 1024 true else
    let z := hop go m p 5 u (y-unit)
    if z[1024] then z else down4 unit cap go p s (shrink z p.cls 5) m

@[specialize] def down6 (unit cap : UInt32) (go : Step) (p : @& Rates) (s : UInt32) (u : Board) (m : Hint) : Board :=
    let y := s + p.f
    if y ≤ unit then change u p.cls 6 false else
    if y-unit > cap then u.set 1024 true else
    let z := hop go m p 6 u (y-unit)
    if z[1024] then z else down5 unit cap go p s (shrink z p.cls 6) m

@[specialize] def fast6 (unit cap : UInt32) (go : Step) (p : @& Rates) (s : UInt32) (u : Board) (m : Hint) : Board :=
    let y := s + p.f
    if y ≤ unit then change u p.cls 6 false else
    if y-unit > cap then u.set 1024 true else
    let z := hop go m p 6 u (y-unit)
    if z[1024] then z else
    if m=.fresh then down5 unit cap go p s z m
    else down4 unit cap go p s (shrink z p.cls 5) m

@[always_inline] def probe1 (t : @& Book) (go : Step) (m : Hint) (s : UInt32) (u : Board) (v : Address) : Board :=
    let q := t.dues.uget v.val v.property
    if s+q.a ≤ t.unit then u else
    if u[q.cls.a.val] then u else
    down1 t.unit t.cap go q s (change u q.cls 1 true) m
@[always_inline] def probe2 (t : @& Book) (go : Step) (m : Hint) (s : UInt32) (u : Board) (v : Address) : Board :=
    let q := t.dues.uget v.val v.property
    if s+q.b ≤ t.unit then u else
    if u[q.cls.a.val] then u else
    if u[q.cls.b.val] then
      if s+q.get 1 ≤ t.unit then u else down1 t.unit t.cap go q s (change u q.cls 1 true) m
    else
    down2 t.unit t.cap go q s (change u q.cls 2 true) m
@[always_inline] def probe3 (t : @& Book) (go : Step) (m : Hint) (s : UInt32) (u : Board) (v : Address) : Board :=
    let q := t.dues.uget v.val v.property
    if s+q.c ≤ t.unit then u else
    if u[q.cls.a.val] then u else
    if u[q.cls.b.val] then
      if s+q.get 1 ≤ t.unit then u else down1 t.unit t.cap go q s (change u q.cls 1 true) m
    else
    if u[q.cls.c.val] then
      if s+q.get 2 ≤ t.unit then u else down2 t.unit t.cap go q s (change u q.cls 2 true) m
    else
    down3 t.unit t.cap go q s (change u q.cls 3 true) m
@[always_inline] def probe4 (t : @& Book) (go : Step) (m : Hint) (s : UInt32) (u : Board) (v : Address) : Board :=
    let q := t.dues.uget v.val v.property
    if s+q.hi4 ≤ t.unit then u else
    if u[q.cls.a.val] then u else
    if u[q.cls.b.val] then
      if s+q.get 1 ≤ t.unit then u else down1 t.unit t.cap go q s (change u q.cls 1 true) m
    else
    if u[q.cls.c.val] then
      if s+q.get 2 ≤ t.unit then u else down2 t.unit t.cap go q s (change u q.cls 2 true) m
    else
    if u[q.cls.d.val] then
      if s+q.get 3 ≤ t.unit then u else down3 t.unit t.cap go q s (change u q.cls 3 true) m
    else
    down4 t.unit t.cap go q s (change u q.cls 4 true) m
@[always_inline] def probe5 (t : @& Book) (go : Step) (m : Hint) (s : UInt32) (u : Board) (v : Address) : Board :=
    let q := t.dues.uget v.val v.property
    if s+q.hi5 ≤ t.unit then u else
    if u[q.cls.a.val] then u else
    if u[q.cls.b.val] then
      if s+q.get 1 ≤ t.unit then u else down1 t.unit t.cap go q s (change u q.cls 1 true) m
    else
    if u[q.cls.c.val] then
      if s+q.get 2 ≤ t.unit then u else down2 t.unit t.cap go q s (change u q.cls 2 true) m
    else
    if u[q.cls.d.val] then
      if s+q.get 3 ≤ t.unit then u else down3 t.unit t.cap go q s (change u q.cls 3 true) m
    else
    if u[q.cls.e.val] || u[q.cls.f.val] then
      if s+q.get 4 ≤ t.unit then u else down4 t.unit t.cap go q s (change u q.cls 4 true) m
    else
    down5 t.unit t.cap go q s (change u q.cls 5 true) m
@[always_inline] def probe6 (t : @& Book) (go : Step) (m : Hint) (s : UInt32) (u : Board) (v : Address) : Board :=
    let q := t.dues.uget v.val v.property
    if s+q.hi ≤ t.unit then u else
    if u[q.cls.a.val] then u else
    if u[q.cls.b.val] then
      if s+q.get 1 ≤ t.unit then u else down1 t.unit t.cap go q s (change u q.cls 1 true) m
    else
    if u[q.cls.c.val] then
      if s+q.get 2 ≤ t.unit then u else down2 t.unit t.cap go q s (change u q.cls 2 true) m
    else
    if u[q.cls.d.val] then
      if s+q.get 3 ≤ t.unit then u else down3 t.unit t.cap go q s (change u q.cls 3 true) m
    else
    if u[q.cls.e.val] || u[q.cls.f.val] then
      if s+q.get 4 ≤ t.unit then u else down4 t.unit t.cap go q s (change u q.cls 4 true) m
    else
    fast6 t.unit t.cap go q s (change u q.cls 6 true) m

@[specialize] def scan (t : @& Book) (go : Step) (s : UInt32) (r : Phase) (u : Board) : (xs : @& Nav) → Board
 | .bad => u.set 1024 true
 | .nil => u
 | .head i gs =>
    let u := probe6 t go .fresh s u i
    if u[1024] then u else scan t go s r u gs
 | .use0 _ _ _ x0 x1 x2 x3 x4 =>
    if r=.stop then u else
    if r=.five then
      let u := probe6 t go .one s u x2
      if u[1024] then u else
      let u := probe4 t go .fresh s u x3
      if u[1024] then u else
      probe4 t go .fresh s u x4
    else
    let u := if r=.four ∨ r=.deep then probe1 t go .fresh s u x0 else probe4 t go .fresh s u x0
    if u[1024] then u else
    let u := if r=.deep then probe1 t go .fresh s u x1 else probe5 t go .fresh s u x1
    if u[1024] then u else
    let u := probe6 t go .fresh s u x2
    if u[1024] then u else
    let u := probe6 t go .fresh s u x3
    if u[1024] then u else
    probe4 t go .fresh s u x4
 | .use1 x0 x1 =>
    if r=.stop then u else
    let u := probe6 t go (advance r) s u x0
    if u[1024] then u else
    if r=.up4 then probe1 t go .fresh s u x1 else
    if r=.up3 then probe2 t go .fresh s u x1 else
    if r=.up2 then probe3 t go .fresh s u x1 else
    probe4 t go .fresh s u x1

def walk (t : @& Book) : Nat → Step
  | 0 => fun _ _ u _ => u
  | n+1 => fun m v u s => scan t (walk t n) s m u v

def generic (d : EndNames.Code) (a : Turbo.Book) (u : Tile.Board) :=
  decide (d.c.cap ≤ d.c.unit ∧ d.c.unit ≤ 100000) &&
   !(scan a (walk a 137) 0 .usual (Board.ofFn (fun i=>u[i.val])) lead)[1024]
def check (d : EndNames.Code) :=
  let u := Tile.start d
  generic d (AStage.direct d u) u
end Seven.ALane

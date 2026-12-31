import AStage

namespace Seven.ARoute
open Turbo

inductive Hint where
  | fresh | one | two | three | four
deriving BEq,Repr

inductive Phase where
  | usual | four | deep | five | up1 | up2 | up3 | up4 | stop
deriving BEq,Repr

@[always_inline] instance : DecidableEq Hint := fun a b => by
  cases b <;> cases a <;> first | exact isTrue rfl | exact isFalse (by intro h;cases h)

@[always_inline] instance : DecidableEq Phase := fun a b => by
  cases b <;> cases a <;> first | exact isTrue rfl | exact isFalse (by intro h;cases h)

@[always_inline] def after (m : Hint) (k : Nat) : Phase :=
  if k=6 then
    match m with
    | .fresh => .up1
    | .one => .up2
    | .two => .up3
    | .three => .up4
    | .four => .stop
  else if k=5 then if m=.fresh then .five else .stop
  else if k=4 then if m=.fresh then .four else .deep
  else .usual

@[always_inline] def next (p : Rates) (k : Nat) :=
  if k=6 then p.pick.f else if k=5 then p.pick.e else if k=4 then p.pick.d
  else if k=3 then p.pick.c else if k=2 then p.pick.b else p.pick.a

@[always_inline] def advance : Phase → Hint
  | .up1 => .one
  | .up2 => .two
  | .up3 => .three
  | .up4 => .four
  | _ => .fresh

structure Op where
  idx : Address
  full : Nat
  width : Nat
  mark : Hint

def recipe : Nav → Phase → List Op
 | .use1 a b, r =>
    let w := match r with | .up2 => 3 | .up3 => 2 | .up4 => 1 | .stop => 0 | _ => 4
    [⟨a,6,if r=.stop then 0 else 6,advance r⟩,⟨b,4,w,.fresh⟩]
 | .use0 _ _ _ a b c d e, r =>
   let x := match r with | .stop | .five => 0 | .four | .deep => 1 | _ => 4
   let y := match r with | .stop | .five => 0 | .deep => 1 | _ => 5
   [⟨a,4,x,.fresh⟩,⟨b,5,y,.fresh⟩,
    ⟨c,6,if r=.stop then 0 else 6,if r=.five then .one else .fresh⟩,
    ⟨d,6,if r=.stop then 0 else if r=.five then 4 else 6,.fresh⟩,
    ⟨e,4,if r=.stop then 0 else 4,.fresh⟩]
 | _,_ => []

def proper : Nav → Bool
 | .use1 .. | .use0 .. => true
 | _ => false

def ids (g : Tile.Tags) := [g.a,g.b,g.c,g.d,g.e,g.f]
def slots (g : Tile.Tags) (k : Nat) := (ids g).take (if 5≤k then 6 else k)
def atSlot (i : Address) := AStage.scheme.uget i.val i.property

def forward (i : Address) := match (atSlot i).pick.f with
  | .use1 a _ => a
  | _ => i
def prior (i : Address) := forward (forward (forward (forward i)))
def steps : Hint → Nat
  | .fresh => 0 | .one => 1 | .two => 2 | .three => 3 | .four => 4
def history : Nat → Address → List Tile.Id
  | 0,_ => []
  | k+1,v =>
    let a := prior v
    ids (atSlot a).cls ++ history k a

def need (i : Address) (m : Hint) := history (steps m) i
def bound (xs : List Tile.Id) (c : Tile.Tags) :=
  if c.a ∈ xs then 0 else if c.b ∈ xs then 1 else
  if c.c ∈ xs then 2 else if c.d ∈ xs then 3 else
  if c.e ∈ xs ∨ c.f ∈ xs then 4 else 6

def fits (xs : List Tile.Id) (o : Op) : Bool :=
  decide (o.width ≤ 6 ∧ min o.full (bound xs (atSlot o.idx).cls) ≤ o.width) &&
    (need o.idx o.mark).all (fun i => xs.contains i)

def transfer (i : Address) (m : Hint) (k : Nat) : Bool :=
  let q := atSlot i
  let xs := slots q.cls k ++ need i m
  let v := next q k
  proper v && (recipe v (after m k)).all (fits xs)

def valid (i : Address) :=
  decide (ids (atSlot i).cls).Nodup &&
    [Hint.fresh,.one,.two,.three,.four].all fun m =>
      [1,2,3,4,5,6].all (transfer i m)

def addr (v : Fin 5040) : Address :=
 ⟨USize.ofNat32 v.val (by have := v.isLt;omega),v.isLt⟩
def checked := (List.finRange 5040).all (fun i => valid (addr i))
end Seven.ARoute

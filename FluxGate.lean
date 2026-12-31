import Narrow
namespace Seven.PositiveBridge.High.Flux

def profiles : List (Nat × Nat) :=
  [(42,13),(44,14),(45,14),(46,15),(47,15),(48,16),(49,16),(50,16),(51,17),(52,17),
   (53,17),(54,18),(55,18),(57,19),(58,19),(60,20),(61,20),(63,21),(66,22),(69,23)]

def choose (n m : Nat) (p : Nat × Nat) :=
  if n*(5*p.1+p.2) ≤ p.1*m then p.1 else 0

def maxLength (n m : Nat) := (profiles.map (choose n m)).foldr max 0
def cache := Array.ofFn fun i : Fin 70 => Array.ofFn fun j : Fin 415 => maxLength i j
def ceiling (n m : Nat) := Sole.read cache maxLength n m

abbrev IndexSet := Std.HashSet (Nat × Nat)
def keys (cs : List WholeGate.Code) : IndexSet := Std.HashSet.ofList (cs.map fun c=>(c.rows,c.mask))
def listed (set : IndexSet) (pre : Path) :=
  !(profiles.contains (pre.length,size pre-5*pre.length)) || !possible pre ||
    set.contains (pre.length,(Lead.mark pre).mask)

abbrev Tree := Nat → Bool → Nat → Nat → Nat → Nat → Path → Bool
def advance (t : Fast.Table) (go : Tree) (v : Nat) (b : Bool) (used n m bound : Nat)
    (pre : Path) (k : Nat) :=
  if (k=6 ∧ !b) ∨ 223*(n+1)>42*(m+k) then true else
  let top := min bound (ceiling (n+1) (m+k))
  if top≤n then true else
  let h := reserved t v k
  if h &&& used != 0 then true else
  let w := (t.get v k).last
  let seen := used ||| h
  let next := (v,k)::pre
  Fast.all5 fun j=>
    let allow:=lock w j
    if k=6 ∧ !allow then true else go (t.next w j) allow seen (n+1) (m+k) top next

def walk (t : Fast.Table) (offer : Offer) : Nat → Tree
 | 0,v,b,_,n,m,_,pre => stop offer v b n m pre
 | i+1,v,b,h,n,m,top,pre =>
    stop offer v b n m pre &&
    (decide (top≤n) || ((List.range 6).all (fun j=>advance t (walk t offer i) v b h n m top pre (j+1))))

def covered (set : IndexSet) :=
  walk (Sole.stored plain) (listed set) 69 0 true 0 0 0 69 []
end Seven.PositiveBridge.High.Flux

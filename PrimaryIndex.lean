import PrimaryData
import ForestStarts

namespace Seven.Forest.Primary
open Beginnings Scopes

private def digit (n : Nat) := (positions[n]?.getD 48).toNat - 48

def index (n : Nat) := digit (3*n) + 64*digit (3*n+1) + 4096*digit (3*n+2)

def inverse (_defer : Unit := ()) := Std.HashMap.ofList ((List.range 35348).map (fun n=>(index n,n)))

def rowNo (i : Nat) := inverse[i]?.getD 35348

def routed (i : Nat) : Bool :=
  let n := rowNo i
  n < 35348 && index n == i

def rows (n : Nat) := (table (index n)).1.reverse

def verifyNumbering (_defer : Unit := ()) :=
  (List.range 35348).all fun n =>
    let i := index n
    i < 161706 && retained i && textFor i == "01" && rowNo i == n

def restRoot (d : Reader α) (p : α) (i j : Nat) :=
  if routed i then some j else oneRoot table d p i j

def restBatch (d : Reader α) (p : α) (lo hi size : Nat) :=
  feed (restRoot d p) (List.range' lo (hi-lo)) 0 == some size

end Seven.Forest.Primary

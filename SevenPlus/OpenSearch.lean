import SevenPlus.MicroCheck

namespace Seven.OpenSearch
open ShortHoles
abbrev Sequence := List Micro.Token

private theorem compose (m n : Nat) (x : Word) :
    iter rot m (iter rot n x) = iter rot (m+n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (rot x)

def shift (x : Word) : Nat :=
  if x.a = 6 then 0 else if x.b = 6 then 1 else if x.c = 6 then 2
  else if x.d = 6 then 3 else if x.e = 6 then 4 else if x.f = 6 then 5 else 6

theorem shift_lt (x : Word) : shift x < 7 := by
  unfold shift
  repeat' first | omega | split

def canonical (x : Word) := iter rot (shift x) x

theorem different {x y : Word} (h : Apart x y) : canonical x ≠ canonical y := by
  intro eq
  have sx := shift_lt x
  have sy := shift_lt y
  have g := congrArg (iter rot (7-shift y)) eq
  unfold canonical at g
  rw [compose,compose,show 7-shift y+shift y=7 by omega] at g
  have cycle : ∀ z : Word, iter rot 7 z = z := fun _ => rfl
  rw [cycle] at g
  let k := 7-shift y+shift x
  change iter rot k x = y at g
  by_cases lt : k<7
  · exact h ⟨k,lt⟩ g
  · rw [show k=(k-7)+7 by omega,← compose,cycle] at g
    exact h ⟨k-7,by omega⟩ g

def room : Nat → Word → List Word → Nat
  | 0,_,_ => 0
  | fuel+1,x,seen => if canonical x ∈ seen then 0 else 1+room fuel (tau x) seen

theorem room_lower (n fuel : Nat) (hf : n < fuel) (x : Word) (seen : List Word)
    (fresh : ∀ y ∈ row n x, canonical y ∉ seen) : n+1 ≤ room fuel x seen := by
  induction n generalizing x fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f => simp [room,fresh x (by simp [row])]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have tail := ih f (by omega) (tau x) (fun y hy => fresh y (by simp [row,hy]))
      rw [room,ite_eq_right (fresh x (by simp [row]))]
      omega

def enumerate (rising : Bool) : Nat → Nat → Int → Word → List Word → List Sequence
  | 0,_,_,_,_ => [[]]
  | n+1,b,d,x,seen =>
    let t := room 6 x seen
    if t = 0 ∨ bound n + (6-t) > b then [] else
    (List.finRange 6).reverse.flatMap fun i =>
      let k : Nat := i.val+1
      let z := d+4*(k : Int)-21
      if k > t ∨ bound n + (5-i.val) > b ∨ (rising = true ∧ z ≤ 0) then [] else
      if n = 0 then [[(x,k)]] else
      let past := (row i.val x).map canonical ++ seen
      (List.finRange 5).flatMap fun j =>
        (enumerate rising n (b-(5-i.val)) z (advance x (i,j)) past).map ((x,k)::·)

def scoreRise : Int → List Step → Prop
  | _, [] => True
  | d, (i,_)::ps =>
    let z := d + 4*((i.val+1 : Nat) : Int)-21
    0 < z ∧ scoreRise z ps

def exactLength (rising : Bool) (target n : Nat) : List Sequence :=
  if target ≤ 3*n then enumerate rising n ((3*n-target)/4) 0 unit [] else []

def short (_defer : Unit := ()) := (List.range 21).flatMap (exactLength false 21)
def long (_defer : Unit := ()) := (List.range 8).flatMap (fun k => exactLength false 22 (21+k))
def leads (_defer : Unit := ()) := exactLength true 1 20

end Seven.OpenSearch

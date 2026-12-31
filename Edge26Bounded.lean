import Edge26CycleWalk
namespace Seven.Edge26Loss
open ShortHoles
open Micro (Token)
open Seven.SmallLoss (center)

private abbrev Work := List (Unit → Bool)
private abbrev Split := Word → Nat → Nat → List Token → Used → Work
private def compute (f : Unit → Bool) := f ()

private def buds (d : Nat) (more : Split) (start : Word) (l m : Nat) (acc : List Token) :
    Nat → Nat → Word → Used → Work
  | 0, _, _, _ => []
  | fuel+1, k, x, used =>
    let c := center x
    if used.contains c then [] else
    let u := used.insert c
    (if fits d l (m+k) then (List.finRange 5).flatMap fun j =>
       more (next x j) l (m+k) ((start,k)::acc) u
     else []) ++ buds d more start l m acc fuel (k+1) (tau x) u

private theorem buds_eq (d : Nat) (more : Split) (test : Search)
    (ht : ∀ x l m a u, (more x l m a u).all compute = test x l m a u)
    (start : Word) (l m : Nat) (a : List Token) (fuel k : Nat) (x : Word) (used : Used) :
    (buds d more start l m a fuel k x used).all compute = grow d test start l m a fuel k x used := by
  induction fuel generalizing k x used with
  | zero => rfl
  | succ f ih =>
    by_cases e : used.contains (center x)=true
    · simp only [buds,grow,e,↓reduceIte,List.all_nil]
    · by_cases ok : fits d l (m+k) <;>
        simp [buds,grow,e,ok,List.all_append,List.all_flatMap,ht,ih]

private def fork (d : Nat) : Nat → Nat → Split
  | 0, n => fun x l m a u => [fun _ => scan d n x l m a u]
  | _+1, 0 => fun x l m a u => [fun _ => scan d 0 x l m a u]
  | k+1, n+1 => fun x l m a u =>
    (fun _ => stop d x l m a) :: buds d (fork d k n) x (l+1) m a 6 1 x u

private theorem fork_eq (d k n : Nat) (x : Word) (l m : Nat) (a : List Token) (u : Used) :
    (fork d k n x l m a u).all compute = scan d n x l m a u := by
  induction k generalizing n x l m a u with
  | zero => simp [fork,compute]
  | succ k ih =>
    cases n with
    | zero => simp [fork,compute]
    | succ n =>
      rw [fork,List.all_cons,buds_eq _ _ _ (ih n)]
      rfl

private def pending (ds : List Nat) : Work :=
  ds.flatMap fun d => fork d 8 (quota d) unit 0 0 [] {}

private def independent (ds : List Nat) :=
  ((pending ds).map fun f => Task.spawn f).all Task.get

private theorem sufficient (ds : List Nat) (ok : independent ds = true) :
    ds.all check = true := by
  have yes : (pending ds).all compute = true := by
    rw [independent, List.all_map] at ok
    exact ok
  rw [pending,List.all_flatMap] at yes
  simp only [fork_eq] at yes
  exact yes

theorem walked : (List.range 6).all check = true := by
  apply sufficient
  native_decide
end Seven.Edge26Loss

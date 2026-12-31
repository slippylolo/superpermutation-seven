import ForestQuick
import SevenPlus.Bitmap
import SevenPlus.Survey

namespace Beginnings.CountParts
open ForestMasks
open Scopes

private theorem divide (f : Test) (n k : Nat) (s : State) (h : List Row) (u : Result) :
    quick f (k.add n) s h u = (frames n s h).foldl (fun v x=>quick f k x.2 x.1 v) u := by
  induction n generalizing s h u with
  | zero => rfl
  | succ n ih => simp only [quick,frames,List.foldl_flatMap,ih]

def sectionRun (i j : Nat) (u : Result) : Result :=
  let rest := (frames 11 root [fixed]).drop i
  (if j = 0 then rest else rest.take j).foldl
    (fun v x => quick (checkCold retained guarded) 8 x.2 x.1 v) u

theorem joinParts {i j : Nat} {u v w : Result} (pos : j≠0)
    (left : sectionRun i j u = v) (right : sectionRun (i+j) 0 v = w) :
    sectionRun i 0 u = w := by
  simp only [sectionRun, pos, ↓reduceIte] at *
  rw [←left,←List.drop_drop,←List.foldl_append,List.take_append_drop] at right
  exact right

theorem finishParts (ok : sectionRun 0 0 ⟨0,0,true⟩ = ⟨161706,61087,true⟩) :
    survey retained guarded = ⟨161706,61087,true⟩ := by
  apply selected
  exact (divide _ 11 8 root [fixed] _).trans ok

abbrev Checkpoint := Nat × Nat × Nat

def checks (i : Nat) (u : Result) : List Checkpoint → List (Task Bool)
  | [] => [Task.spawn fun _ => decide (sectionRun i 0 u = ⟨161706,61087,true⟩)]
  | (j,k,n)::xs =>
    let v : Result := ⟨k,n,true⟩
    (Task.spawn (prio := if u.pos + 6000 < k then 1 else 0) fun _ => decide (j≠0 ∧ sectionRun i j u = v)) :: checks (i+j) v xs

theorem checks_ok (xs : List Checkpoint) (i : Nat) (u : Result)
    (ok : (checks i u xs).all Task.get = true) :
    sectionRun i 0 u = ⟨161706,61087,true⟩ := by
  induction xs generalizing i u with
  | nil => simpa [checks,Task.spawn] using ok
  | cons x xs ih =>
    obtain ⟨j,k,n⟩ := x
    simp only [checks,List.all_cons,Task.spawn,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact joinParts ok.1.1 ok.1.2 (ih _ _ ok.2)

def verifyParts (xs : List Checkpoint) := (checks 0 ⟨0,0,true⟩ xs).all Task.get

theorem checkedParts (xs : List Checkpoint) (ok : verifyParts xs = true) :
    survey retained guarded = ⟨161706,61087,true⟩ :=
  finishParts (checks_ok xs _ _ ok)
end Beginnings.CountParts

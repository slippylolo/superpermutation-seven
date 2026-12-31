import ForestVerify
import SevenPlus.ForestSound

namespace Beginnings.ForestMasks
open Scopes

def checkCold (pick extra : Choice) (v : Result) (x : Frame) : Result :=
  if pick v.pos then ⟨v.pos+1,v.count+1,v.passed⟩
  else ⟨v.pos+1,v.count,v.passed && cold (extra v.pos) 117 20
    (point x.2 (marks x.2.taken.toList)) x.1⟩

def checkHot (pick : Choice) (name : Program) (v : Result) (x : Frame) : Result :=
  if pick v.pos then
    let t := name v.pos x.2.last
    ⟨v.pos+1,v.count+count 120 t,v.passed && hot 120 t
        (point x.2 (marks x.2.taken.toList)) 20 (fiveCount x.1) x.1⟩
  else ⟨v.pos+1,v.count,v.passed⟩

abbrev Test := Result → Frame → Result

def refines (f g : Test) :=
  ∀ v x, (f v x).passed=true → v.passed=true ∧ f v x=g v x

theorem cold_refines (a b : Choice) : refines (checkCold a b) (inspect a b) := by
  intro v x ok
  by_cases useIt : a v.pos=true
  · simpa [checkCold,inspect,useIt] using ok
  · simp only [checkCold,ite_eq_right useIt,Bool.and_eq_true] at ok
    have h := cold_ok _ _ _ _ _ (initial x.2) ok.2
    simp [checkCold,inspect,useIt,h,ok.1,ok.2]

theorem hot_refines (a : Choice) (b : Program) : refines (checkHot a b) (work a b) := by
  intro v x ok
  by_cases useIt : a v.pos=true
  · simp only [checkHot,ite_eq_left useIt,Bool.and_eq_true] at ok
    have h := hot_ok _ _ _ _ _ _ (initial x.2) ok.2
    simp [checkHot,work,useIt,h,ok.1,ok.2]
  · simpa [checkHot,work,useIt] using ok

def quick (f : Test) : Nat → State → List Row → Result → Result
  | 0,s,h,v => f v (h,s)
  | n+1,s,h,v => (children s).foldl (fun u e => quick f n (advance s e.1 e.2) (e.2::h) u) v

def run (f : Test) := quick f 19 root [fixed] ⟨0,0,true⟩

private theorem quick_eq (f : Test) (n : Nat) (s : State) (h : List Row) (v : Result) :
    quick f n s h v=(frames n s h).foldl f v := by
  induction n generalizing s h v with
  | zero => rfl
  | succ n ih => simp only [quick,frames,List.foldl_flatMap,ih]

private theorem same (h : refines f g) (xs : List Frame) (v : Result)
    (ok : (xs.foldl f v).passed=true) :
    v.passed=true ∧ xs.foldl f v=xs.foldl g v := by
  induction xs generalizing v with
  | nil => exact ⟨ok,rfl⟩
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := ih (f v x) ok
    obtain ⟨yes,eq⟩ := h v x head
    exact ⟨yes,by rw [List.foldl_cons,List.foldl_cons,rest,eq]⟩

theorem selected (ok : run (checkCold pick extra)=⟨n,m,true⟩) :
    survey pick extra=⟨n,m,true⟩ := by
  rw [run,quick_eq] at ok
  rw [survey,sweep_frames,←(same (cold_refines pick extra) _ _ (congrArg Result.passed ok)).2,ok]

theorem covered (ok : run (checkHot pick name)=⟨n,m,true⟩) :
    report pick name=⟨n,m,true⟩ := by
  rw [run,quick_eq] at ok
  rw [report,stream,←(same (hot_refines pick name) _ _ (congrArg Result.passed ok)).2,ok]
end Beginnings.ForestMasks

import SevenPlus.Physical
import SevenPlus.ForestSound

namespace Seven.ExtendScan
open Beginnings Scopes
abbrev Labels := List (List Row)

def check (labels : Labels) (a : Scope) : Bool :=
  match a.kind with
  | .extend => labels.contains a.rows
  | _ => true

def advanceScan (labels : Labels) (progress : Nat × Bool) (x : Frame) : Nat × Bool :=
  (progress.1+1, progress.2 &&
    (!retained progress.1 || (tasks 120 (job progress.1 x.2.last) x.1).all (check labels)))

def scan (labels : Labels) : Nat → State → List Row → Nat × Bool → Nat × Bool
  | 0, s, h, v => advanceScan labels v (h,s)
  | n+1, s, h, v => (children s).foldl (fun u e =>
      scan labels n (advance s e.1 e.2) (e.2::h) u) v

def covered (labels : Labels) :=
  (scan labels 19 root [fixed] (0,true)).2

theorem scan_eq (labels : Labels) (n : Nat) (s : State) (h : List Row) (v : Nat × Bool) :
    scan labels n s h v = (frames n s h).foldl (advanceScan labels) v := by
  induction n generalizing s h v with
  | zero => rfl
  | succ n ih => simp only [scan,frames,List.foldl_flatMap,ih]

theorem seen (labels : Labels) (xs : List Frame) (v : Nat × Bool)
    (ok : (xs.foldl (advanceScan labels) v).2 = true) :
    v.2 = true ∧ ∀ a ∈ entries retained job v.1 xs, a.kind = .extend → a.rows ∈ labels := by
  induction xs generalizing v with
  | nil => simpa [entries] using ok
  | cons x xs ih =>
    have step := ih (advanceScan labels v x) (by simpa only [List.foldl_cons] using ok)
    simp only [advanceScan,Bool.and_eq_true] at step
    refine ⟨step.1.1,?_⟩
    intro a mem kind
    simp only [entries] at mem
    by_cases k : retained v.1 = true
    · simp only [k,↓reduceIte,List.mem_append] at mem
      rcases mem with m|m
      · have t : (tasks 120 (job v.1 x.2.last) x.1).all (check labels) = true := by
          simpa [k] using step.1.2
        have := List.all_eq_true.mp t a m
        simpa [check,kind] using this
      · exact step.2 a m kind
    · simp only [k,Bool.false_eq_true,↓reduceIte] at mem
      exact step.2 a mem kind

theorem covered_ok {labels : Labels} (h : covered labels = true) :
    ∀ a ∈ obligations retained job, a.kind = .extend → a.rows ∈ labels := by
  simp only [covered,scan_eq] at h
  exact (seen labels _ _ h).2

end Seven.ExtendScan

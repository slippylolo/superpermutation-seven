import ForestRun
import SevenPlus.ForestSound
import SevenPlus.Physical

namespace Seven.Forest
open Beginnings Scopes

abbrev Start := List Row × Word
abbrev Table := Nat → Start
variable (table : Table)

def inspectAt (v : Nat × Bool) (x : Frame) : Nat × Bool :=
  (v.1+1,v.2 && (!retained v.1 || (v.1 < 161706 && table v.1 == (x.1,x.2.last))))

def surveyAt : Nat → State → List Row → Nat × Bool → Nat × Bool
  | 0,s,h,v => inspectAt table v (h,s)
  | n+1,s,h,v => (children s).foldl (fun u e =>
      surveyAt n (advance s e.1 e.2) (e.2::h) u) v

def bound := (surveyAt table 19 root [fixed] (0,true)).2

private theorem surveyAt_eq (n : Nat) (s : State) (h : List Row) (v : Nat × Bool) :
    surveyAt table n s h v=(frames n s h).foldl (inspectAt table) v := by
  induction n generalizing s h v with
  | zero => rfl
  | succ n ih => simp only [surveyAt,frames,List.foldl_flatMap,ih]

def demands (i : Nat) := tasks 120 (job i (table i).2) (table i).1

private theorem aligned (xs : List Frame) (v : Nat × Bool)
    (ok : (xs.foldl (inspectAt table) v).2=true) : v.2=true ∧
    ∀ a ∈ entries retained job v.1 xs, ∃ i, i < 161706 ∧ retained i=true ∧ a∈demands table i := by
  induction xs generalizing v with
  | nil => simp_all [entries]
  | cons x xs ih =>
    obtain ⟨head,more⟩ := ih (inspectAt table v x) ok
    change ∀ a ∈ entries retained job (v.1+1) xs, _ at more
    simp only [inspectAt,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at head
    refine ⟨head.1,?_⟩
    intro a m
    by_cases keep : retained v.1=true
    · simp [keep] at head
      simp only [entries,keep,↓reduceIte,List.mem_append] at m
      rcases m with first | later
      · exact ⟨v.1,head.2.1,keep,by simpa [demands,head.2.2] using first⟩
      · exact more a later
    · exact more a (by simpa [entries,keep] using m)

theorem authentic (ok : bound table=true) (m : a∈obligations retained job) :
    ∃ i, i < 161706 ∧ retained i=true ∧ a∈demands table i := by
  rw [bound,surveyAt_eq] at ok
  exact (aligned table _ _ ok).2 a m

def oneRoot (d : Reader α) (p : α) (i j : Nat) : Option Nat :=
  if retained i then
    let x := table i
    walk d p 120 (job i x.2) x.1 20 j
  else some j

def batch (d : Reader α) (p : α) (lo hi size : Nat) :=
  feed (oneRoot table d p) (List.range' lo (hi-lo)) 0 == some size

theorem processed {size : Nat} (ok : batch table d p lo hi size=true) (lower : lo ≤ i) (upper : i < hi)
    (keep : retained i=true) (m : a ∈ demands table i) (whole : a.kind=.whole) :
    ∃ u : List Row, u.IsPrefix a.rows ∧ (d.fallback a.rows=true ∨ ∃ j, d.hit p j u=true) := by
  have mem : i ∈ List.range' lo (hi-lo) := by
    exact List.mem_range'.mpr ⟨i-lo,by omega,by omega⟩
  obtain ⟨j,k,h⟩ := fed _ _ 0 size (beq_iff_eq.mp ok) mem
  simp only [oneRoot,keep,↓reduceIte] at h
  exact walked d p 120 _ _ 20 j k h m whole
end Seven.Forest

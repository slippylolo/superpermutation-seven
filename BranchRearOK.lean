import BranchRear
import ExceptDepth
namespace Seven.LongScan

theorem rear_ok (c : WholeGate.Code) (q : Task) (one two best : Int)
    (hb : Nat → Int)
    (ok : D<28 ∨ rear c q one two best (prepared c true) hb (Slab.pack u) s D n 0 = true) :
    swapNext c q one two best (prepared c true) hb u s D n 0 = true := by
  apply Bool.or_eq_true_iff.mpr
  rcases ok with small|pass
  · left;exact decide_eq_true (by omega)
  rcases Bool.or_eq_true_iff.mp pass with early|rest
  · left;exact early
  right
  exact drill_ok (c:=c) rfl (by intro; rfl) rest

theorem heights_le (t : Fast.Table) (m k : Nat) : ∀ w, (ceilings t m k).read w ≤ t.m := by
  induction k with
  | zero => simp [ceilings,cache_eq]
  | succ k ih =>
    intro w
    rw [ceilings,cache_eq]
    exact Int.le_trans (Int.min_le_left _ _) (ih w)

def Joint.sound (front : Joint) :=
  ∀ (c : WholeGate.Code) (q : Task) (one two best : Int) (steps : Nat),
  let b := prepared c true
  let f := prepared c false
  let hb := (ceilings b c.mask steps).read
  let hf := (ceilings f c.mask steps).read
  q.mode=1 → front c (min one two-best) (rear c q one two best b hb) q.last q.drift c.rows=true →
    swapRun c q best b f hb hf (menus f c.mask hf) one two=true

theorem jointGate_ok {front : Joint} (yes : Joint.sound front)
    (ok : jointGate front c q best0 steps one two=true) :
    swapGate c q best0 steps one two=true := by
  unfold jointGate at ok
  unfold swapGate
  simp only [limits_eq] at ok
  by_cases active : q.mode=1
  · simp only [active,↓reduceIte,Bool.and_eq_true] at ok ⊢
    refine ⟨?_,yes c q _ _ _ steps active ok.2⟩
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp ok.1 with small|test
    · exact .inl small
    exact .inr (drill_ok (c:=c) rfl (by intro; rfl) test)
  · simpa only [active,↓reduceIte] using ok

theorem jointValid_ok {front : Joint} (yes : Joint.sound front)
    (ok : jointValid front c rec d b n=true) : swapValid c rec d b n=true :=
  Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp ok).imp_right (jointGate_ok yes))

end Seven.LongScan

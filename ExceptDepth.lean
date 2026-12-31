import SevenPlus.LongWalk
import ExceptDrill
import SevenPlus.SlabProof
namespace Seven.LongScan
open Slab

theorem seenGrid_eq (c : WholeGate.Code) (v k : Nat) :
    seenGrid v k = pack ((prepared c true).get v k).mask := by
  rw [prepared_eq]
  simp only [seenGrid,Sole.read_eq,seenMask,backwardGeometry,Sole.stored_eq,
    backwardClasses,cache_eq,table,Fast.table,info]

theorem layers_ok (h : a.t = prepared c true)
    (next : ∀ v u s d n y, f v (pack u) s d n y=true → g v u s d n y=true)
    (ok : layers a f v (pack u) s x n low k=true) :
    widths a g v u s x n low k=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [widths]
    rw [layers] at ok
    split
    · rfl
    rename_i no
    simp only [no,↓reduceIte,Bool.and_eq_true] at ok
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,ih ok.2⟩
    apply Bool.or_eq_true_iff.mpr
    by_cases good : (a.allow (x+4*(k+1:Int)-21) && fresh u (a.t.get v (k+1)))=true
    · right
      have mark : seenGrid v (k+1) = pack (a.t.get v (k+1)).mask := by rw [h,seenGrid_eq]
      simp only [Bool.and_eq_true,fresh,beq_iff_eq] at good
      have yes := ok.1
      simp only [good.1,good.2.1,Bool.not_true,Bool.false_or,mark,overlap_false good.2.2,join_ok] at yes
      exact next _ _ _ _ _ _ yes
    · left; simp only [Bool.eq_false_iff.mpr good,Bool.not_false]

theorem drill_ok (h : a.t = prepared c true) (ind : ∀ u, stop 0=stop u)
    (ok : drill a stop k v (pack u) s x n low=true) : scan a stop k v u s x n low=true := by
  induction k generalizing v u s x n low with
  | zero => simpa only [drill,scan,ind u] using ok
  | succ k ih =>
    simp only [drill,ind u,Bool.and_eq_true] at ok
    simp only [scan,Bool.and_eq_true]
    refine ⟨ok.1,?_⟩
    have step (w) (hw : (decide (s+a.high w < a.need) || layers a (drill a stop k) w (pack u) s x n low 6)=true) :
        (decide (s+a.high w < a.need) || widths a (scan a stop k) w u s x n low 6)=true :=
      Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp hw).imp_right (layers_ok h (fun _ _ _ _ _ _=>ih)))
    simp only [Fast.all5,Bool.and_eq_true] at ok ⊢
    exact ⟨⟨⟨⟨step _ ok.2.1.1.1.1,step _ ok.2.1.1.1.2⟩,step _ ok.2.1.1.2⟩,step _ ok.2.1.2⟩,step _ ok.2.2⟩
end Seven.LongScan

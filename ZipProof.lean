import Zippy
import SevenPlus.SlabProof
namespace Seven.PositiveBridge.High.Zip
open Slab
def t := Sole.stored plain
theorem node_eq : node = data t := Sole.read_eq _ _
theorem loop_ok {go : Go} (h : loop bounded go num den v a seen n m top pre = true)
    (lo : 1 ≤ k) (hi : k ≤ 6) (en : k=6 → a=true)
    (d : num*(n+1)≤den*(m+k)) : take bounded go v k seen n m top pre = true := by
  have ok (i) (e : k≤i) : ¬num*(n+1)>den*(m+i) :=
    Nat.not_lt.mpr (Nat.le_trans d (Nat.mul_le_mul_left den (by omega)))
  unfold loop at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with bad|⟨test,h⟩
  · exact (ok 6 hi bad).elim
  by_cases b:k=6
  · simp [en b] at test;simpa [b] using test
  rcases h with bad|⟨test,h⟩
  · exact (ok 5 (by omega) bad).elim
  by_cases b:k=5
  · simpa [b] using test
  rcases h with bad|⟨test,h⟩
  · exact (ok 4 (by omega) bad).elim
  by_cases b:k=4
  · simpa [b] using test
  rcases h with bad|⟨test,h⟩
  · exact (ok 3 (by omega) bad).elim
  by_cases b:k=3
  · simpa [b] using test
  rcases h with bad|⟨test,h⟩
  · exact (ok 2 (by omega) bad).elim
  by_cases b:k=2
  · simpa [b] using test
  rcases h with bad|test
  · exact (ok 1 (by omega) bad).elim
  simpa [show k=1 by omega] using test

theorem every (h : ∀ j, j<5 → f j=true) : Fast.all5 f=true := by simp [Fast.all5,h]
theorem mark_eq (v k) : (node v k).mark=pack (reserved t v k) := by rw [node_eq];rfl
theorem row_eq (v k) : (node v k).row=(v,k) := by rw [node_eq];rfl
theorem outbound (hj : j<5) (h : ¬(k=6 ∧ !lock (t.get v k).last j)) :
    Move.mk (t.next (t.get v k).last j) (lock (t.get v k).last j) ∈ (node v k).out := by
  rw [node_eq]
  exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,by grind⟩,rfl⟩

theorem walks (pass : run false offer num den i v b (pack seen) n m top pre=true) :
    walk t num den offer i v b seen n m pre=true := by
  induction i generalizing v b seen n m pre with
  | zero=>exact pass
  | succ i ih=>
    rw [run] at pass
    rw [walk]
    obtain ⟨a,g⟩:=Bool.and_eq_true_iff.mp pass
    refine Bool.and_eq_true_iff.mpr ⟨a,List.all_eq_true.mpr ?_⟩
    intro j e
    have jlt:=List.mem_range.mp e
    let k:=j+1
    change process t num den _ v b seen n m pre k=true
    simp only [Bool.false_and,Bool.false_or] at g
    simp only [process]
    split
    · rfl
    rename_i l
    split
    · rfl
    rename_i z
    have run:=loop_ok (k:=k) g (by omega) (by omega) (fun eq=>by cases b <;> simp_all) (by omega)
    have dis : seen &&& reserved t v k=0:=by simpa using z
    simp only [take,mark_eq,row_eq,overlap_false dis,Bool.false_eq_true,↓reduceIte,
      Bool.false_and,join_ok] at run
    apply every
    intro u hu
    split
    · rfl
    rename_i edge
    have y := outbound (k:=k) (v:=v) hu edge
    have sent := List.all_eq_true.mp run _ y
    apply ih
    dsimp only at sent
    exact sent
theorem flux (pass : run true offer 223 42 i v b (pack seen) n m top pre=true) :
    Flux.walk t offer i v b seen n m top pre=true := by
  induction i generalizing v b seen n m top pre with
  | zero=>exact pass
  | succ i ih=>
    rw [run] at pass
    rw [Flux.walk]
    obtain ⟨a,g⟩:=Bool.and_eq_true_iff.mp pass
    refine Bool.and_eq_true_iff.mpr ⟨a,?_⟩
    simp only [Bool.true_and,Bool.or_eq_true] at g ⊢
    rcases g with h|g
    · exact Or.inl h
    refine Or.inr (List.all_eq_true.mpr ?_)
    intro j e
    have jlt:=List.mem_range.mp e
    let k:=j+1
    change Flux.advance t _ v b seen n m top pre k=true

    simp only [Flux.advance]
    split
    · rfl
    rename_i l
    split
    · rfl
    rename_i mx
    split
    · rfl
    rename_i z
    have run:=loop_ok (k:=k) g (by omega) (by omega) (fun eq=>by cases b <;> simp_all) (by omega)
    have dis : seen &&& reserved t v k=0:=by rw [Nat.and_comm];simpa using z
    simp only [take,mark_eq,row_eq,overlap_false dis,Bool.false_eq_true,↓reduceIte,
      Bool.true_and,mx,decide_false,join_ok] at run
    apply every
    intro u hu
    split
    · rfl
    rename_i edge
    have y := outbound (k:=k) (v:=v) hu edge
    have sent := List.all_eq_true.mp run _ y
    apply ih
    dsimp only at sent
    exact sent
end Seven.PositiveBridge.High.Zip

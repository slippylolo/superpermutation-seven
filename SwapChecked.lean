import NearPure
import LargeLift
import FourSwapMove
import SwapBook

section

namespace Seven.Cost137.ShortSwap
open ClassTree Prefix Reflection LowFour.Swap NearTri
def line (v y : V) := visits (v,5) ++ visits (y,5)
def bound (p : K → Nat) (a : List V) (U : Int) :=
  ∀ v y (w : List V), mates v y → w.Perm (line v y) → disjoint a w →
    Payment.newValue p w ≤ 2*U

theorem bound.pull (P : Rename.Perm) (h : bound p (a.map (Rename.state P)) U) :
    bound (Rename.pull P p) a U := by
  intro v y w mate re no
  have named : mates (Rename.state P v) (Rename.state P y) := by
    unfold mates at mate ⊢
    simp [Rename.state,mate,List.map_take,List.map_drop]
  have ok := h _ _ (w.map (Rename.state P)) named
    (by simpa [line,mapLine] using re.map (Rename.state P))
    (fun i m n=>no _ (Rename.hits_map P _ _ m) (Rename.hits_map P _ _ n))
  simpa [Rename.newValue_map] using ok

theorem bound.flipBack (h : bound p (flip a) U) : bound (MovePrice.reflected p) a U := by
  intro v y w mate re no
  have pm : (flip w).Perm (line (ref v) (ref y)) := by
    rw [line,turnFive,turnFive]
    have h := (List.reverse_perm w).trans (re.trans (List.reverse_perm _).symm)
    apply List.Perm.trans _ List.perm_append_comm
    simpa [Reflection.flip,line] using h.map rev
  have b := h _ _ _ (reflectMates mate) pm
    (fun i m n=>no _ ((hit_flip _ _).mp m) ((hit_flip _ _).mp n))
  simpa [MovePrice.newValue_flip] using b

theorem bound.back (x : V) (r : Bool) (h : bound p (a.map (MovePrice.trans x r)) U) :
    bound (HighLoss.undoPrice x r p) a U := by
  let P := (Rename.normalize x).symm
  cases r with
  | false => exact bound.pull P h
  | true =>
    apply bound.pull P
    apply bound.flipBack
    intro v y w mate pm no
    apply h v y w mate pm
    intro i m n
    apply no i _ n
    simpa [hits,Reflection.flip,List.map_map,Function.comp_def,MovePrice.trans,P] using m
end Seven.Cost137.ShortSwap

end

section

namespace Seven.Cost137.ShortSwap
open ClassTree Prefix Reflection LowFour.Swap NearTri WholeGate
private theorem leastFound (p : K → Nat) (xs : List K) (ne : xs ≠ []) :
    ∃ a ∈ xs, p a = Payment.least p xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x,.head _,rfl⟩
    | cons y ys =>
      obtain ⟨a,ha,eq⟩ := ih (by simp)
      by_cases small : p x ≤ p a
      · exact ⟨x,.head _,by simp [Payment.least,← eq,small]⟩
      · exact ⟨a,.tail _ ha,by simp [Payment.least,← eq,Nat.le_of_not_ge small]⟩

theorem tested (c : Code) (key : c.fixed a) (paid : c.payable=true)
    (ok : pairs.all (valid c)=true) : bound (Dense.price c.p) a c.unit := by
  intro v y w mate re no
  have mem : item (Index.vId v) ∈ pairs := List.mem_map.mpr ⟨_,List.mem_range.mpr (Index.vId_lt v),rfl⟩
  have t := List.all_eq_true.mp ok _ mem
  simp only [valid,item,agrees mate,Bool.or_eq_true,actual _ 5 (by omega),←List.map_append] at t
  let z := line v y
  have p : w.Perm z := re
  let val := Dense.price c.p
  rcases t with hit|all
  · obtain ⟨i,m,zero⟩ := List.any_eq_true.mp hit
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp m
    exact (no _ (LowLoss.Band.zeroHits c paid key _ (beq_iff_eq.mp zero))
      (List.mem_map.mpr ⟨u,p.mem_iff.mpr um,rfl⟩)).elim
  · have ne : w.map cls ≠ [] := by
      have e := re.length_eq
      simp [line,visits] at e
      intro hh
      have := congrArg List.length hh
      simp at this
      grind
    obtain ⟨i,m,e⟩ := leastFound val _ ne
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp m
    have im : Index.cId (cls u) ∈ z.map (Index.cId ∘ cls) :=
      List.mem_map.mpr ⟨u,p.mem_iff.mp um,rfl⟩
    have hh := of_decide_eq_true (List.all_eq_true.mp all _ im)
    change pay c (z.map (Index.cId ∘ cls)) ≤ 2*c.unit + val (cls u) at hh
    have price : Payment.value val w = Payment.value val z := Payment.permSum _ (p.map cls)
    change Payment.newValue val w ≤ _
    rw [Payment.newValue,price,←e,←pays]
    omega
end Seven.Cost137.ShortSwap

end

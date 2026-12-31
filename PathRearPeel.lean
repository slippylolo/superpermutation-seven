import PathRearStep
namespace Seven.Rear
open Sprint WholeGate Slab LongScan SwiftArms
attribute [local irreducible] graph
set_option maxRecDepth 2048
set_option maxHeartbeats 1500000

theorem peel (h : Good f m) (hi : i < graph.size) (k : i%7 ≠ 0)
    (ok : Seen f i u gap x n) (bound : gap ≤ m)
    (dx : -2856 ≤ x+(4*((i%7:Nat):Int)-21)) :
    Seen f (i-1) u gap x n ∧
    (x+(4*((i%7:Nat):Int)-21) ≤ 0 → -f.u ≤ value f.fees i → overlap u graph[i].mark = false →
      After f graph[i] (Slab.join u graph[i].mark) (gap-value f.fees i)
        (x+(4*((i%7:Nat):Int)-21)) (n+1)) := by
  have sm := ok.1
  have next := graphBounds h.2.1 hi
  by_cases skip : value f.gate i < gap
  · obtain ⟨prev,child⟩ := cut h hi k skip bound
    refine ⟨⟨by omega,.inl prev⟩,fun _ fee _ => ?_⟩
    obtain ⟨pos,below⟩ := child fee
    exact ⟨.inl (.inr pos),.inr (fun j mj => ⟨next j mj,.inl (below j mj)⟩)⟩
  obtain ⟨fuel,pass⟩ := ok.2.resolve_left skip
  cases fuel with
  | zero => cases pass
  | succ fuel =>
    rw [traceRear] at pass
    simp only [hi,skip,k,show ¬ x+(4*((i%7:Nat):Int)-21)< -2856 by omega,
      or_self,↓reduceIte,↓reduceDIte,Bool.and_eq_true] at pass
    refine ⟨seenOf (by omega) pass.2,?_⟩
    intro fall fee dis
    have good := pass.1
    generalize graph[i] = t at next dis good ⊢
    simp only [show ¬ x+(4*((i%7:Nat):Int)-21)>0 by omega,show ¬ value f.fees i < -f.u by omega,decide_false,dis,
      Bool.false_or,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at good
    refine ⟨?_,?_⟩
    · simpa only [Bool.or_eq_true,decide_eq_true_eq] using good.1
    · rcases Bool.or_eq_true_iff.mp good.2 with stop|go
      · exact .inl (of_decide_eq_true stop)
      right
      simp only [Bool.and_eq_true] at go
      intro j mj
      refine seenOf (fuel:=fuel) (next j mj) ?_
      simp only [exits,List.mem_cons,List.mem_nil_iff,or_false] at mj
      rcases mj with rfl|rfl|rfl|rfl|rfl
      · exact go.1.1.1.1
      · exact go.1.1.1.2
      · exact go.1.1.2
      · exact go.1.2
      · exact go.2
end Seven.Rear

import SevenPlus.EndList
import SevenPlus.EndMemory
namespace Beginnings.Short

def viable (s : State) (cost f d w : Nat) : Bool :=
  let c := cost+1+(d-2)
  decide (c ≤ 30 ∧ 38+f ≤ s.score+5*w-26*(d-1)+4*(30-c))

def nearChildren (m : Memory) (s : State) (cost f : Nat) : List Edge :=
  (seams s).flatMap fun d =>
    if viable s cost f d 6 then
      let widths := (List.range 6).filter fun i => viable s cost f d (i+1)
      (orders (free s d).length (free s d)).flatMap fun t =>
        let v := keep s d ++ t
        if permitted s d v then
          (widths.map fun i => (d,v,i+1)).filter (fun e => fit m s d e.2)
        else []
    else []

private theorem kept (e : Edge) (h : e ∈ children s)
    (ok : viable s cost f e.1 e.2.2 = true) : e ∈ nearChildren m s cost f := by
  obtain ⟨d,hd,hh⟩ := List.mem_flatMap.mp h
  obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp hh
  dsimp only at hh
  split at hh
  next hp =>
    obtain ⟨he,hf⟩ := List.mem_filter.mp hh
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have large : viable s cost f d 6 = true := by
      have := List.mem_range.mp hi
      simp only [viable,decide_eq_true_eq] at ok ⊢
      omega
    unfold nearChildren
    refine List.mem_flatMap.mpr ⟨d,hd,?_⟩
    simp only [large,ite_true]
    refine List.mem_flatMap.mpr ⟨t,ht,?_⟩
    simp only [hp,ite_true]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,ok⟩,rfl⟩,by simpa only [fit_eq] using hf⟩
  next => simp at hh

private theorem needed (e : Edge)
    (h : t ∈ stops n (advance s e.1 e.2) (e.2::hist) (f+(if e.2.2 = 5 then 1 else 0))) :
    viable s (hist.length+s.heavy) f e.1 e.2.2 = true := by
  cases n with
  | zero => simp [stops] at h
  | succ n =>
    generalize (if e.2.2 = 5 then 1 else 0) = a at h
    rw [stops] at h
    split at h
    · simp at h
    next hh =>
      simp only [advance,List.length_cons,viable,decide_eq_true_eq] at hh ⊢
      omega

def quick (m : Memory) : Nat → State → List Row → Nat → List (List Row)
  | 0, _, _, _ => []
  | n+1, s, hist, f =>
    let cost := hist.length + s.heavy
    if 30 < cost ∨ s.score+4*(30-cost) < 38+f then [] else
    (if 38+f ≤ s.score then [hist.reverse] else []) ++
    if cost = 30 then [] else
      (nearChildren m s cost f).flatMap fun e =>
        quick m n (progress m s e.1 e.2) (e.2::hist) (f+(if e.2.2 = 5 then 1 else 0))

theorem coversQuick (n : Nat) (s : State) (hist : List Row) (f : Nat) :
    stops n s hist f ⊆ quick m n s hist f := by
  induction n generalizing s hist f with
  | zero => simp [stops,quick]
  | succ n ih =>
    rw [stops,quick]
    split
    · exact List.Subset.refl _
    intro t h
    rcases List.mem_append.mp h with h|h
    · exact List.mem_append_left _ h
    apply List.mem_append_right
    split at h
    · simp at h
    next hh =>
      rw [ite_eq_right hh]
      obtain ⟨e,he,mem⟩ := List.mem_flatMap.mp h
      exact List.mem_flatMap.mpr ⟨e,kept e he (needed e mem),by rw [progress_eq]; exact ih _ _ _ mem⟩
end Beginnings.Short

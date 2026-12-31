import SevenPlus.MotifData

namespace Seven.ShortMotifs
open ShortHoles

private theorem iter_mem_row (k n : Nat) (x : Word) (hk : k ≤ n) :
    iter tau k x ∈ row n x := by
  induction n generalizing x k with
  | zero => have : k = 0 := by omega
            simp [this, row, iter]
  | succ n ih =>
    cases k with
    | zero => simp [row,iter]
    | succ k => exact List.mem_cons_of_mem _ (ih k (tau x) (by omega))

private theorem safe_limit (i : Fin 6) (x : Word) (seen : List Word) (tag : Nat)
    (hf : ∀ z ∈ seen, ∀ y ∈ row i.val x, Apart z y) : i.val < limit tag x seen := by
  unfold limit
  split
  · exact i.isLt
  dsimp only
  split
  · exact i.isLt
  · rename_i z hz
    split
    · rename_i eq
      apply Classical.byContradiction
      intro h
      have hm := iter_mem_row ((tag-1)%6) i.val x (by omega)
      exact hf z (List.mem_of_getElem? hz) _ hm ⟨_,Nat.mod_lt _ (by decide)⟩ eq
    · exact i.isLt

def check : Nat → Nat → Word → List Word → List Micro.Token → Ticket → Bool
  | 0, _, _, _, acc, _ => decide (acc.reverse ∈ prototypes)
  | n+1, b, x, seen, acc, c =>
    let t := limit c.code x seen
    if t = 0 ∨ bound n + (6-t) > b then true else
    (List.finRange 6).all fun i =>
      let k := i.val+1
      if t < k ∨ bound n + (5-i.val) > b then true else
      (List.finRange 5).all fun j =>
        check n (b-(5-i.val)) (advance x (i,j)) (row i.val x ++ seen) ((x,k)::acc)
          (c.child (((if c.code=0 then 6 else (c.code-1)%6)-k)*5+j.val))

theorem sound (ps : List Step) (x : Word) (b : Nat)
    (seen : List Word) (acc : List Micro.Token) (c : Ticket)
    (short : ps.length ≤ 28) (budget : holes ps ≤ b)
    (valid : (trace x ps).Pairwise Apart)
    (fresh : ∀ z ∈ seen, ∀ y ∈ trace x ps, Apart z y)
    (ok : check ps.length b x seen acc c = true) :
    acc.reverse ++ Micro.tokens x ps ∈ prototypes := by
  induction ps generalizing x b seen acc c with
  | nil => simpa [check, Micro.tokens] using ok
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    simp only [trace,List.pairwise_append] at valid
    have hl := safe_limit i x seen c.code (fun z hz y hy =>
      fresh z hz y (List.mem_append_left _ hy))
    have tf : ∀ z ∈ row i.val x ++ seen, ∀ y ∈ trace (advance x (i,j)) ps, Apart z y := by
      intro z hz y hy
      rcases List.mem_append.mp hz with h | h
      · exact valid.2.2 z h y hy
      · exact fresh z h y (List.mem_append_right _ hy)
    simp only [List.length_cons] at short
    have tail := short_bound ps (advance x (i,j)) (by omega) valid.2.1
    change (5-i.val) + holes ps ≤ b at budget
    have h1 : ¬ (limit c.code x seen = 0 ∨ bound ps.length + (6-limit c.code x seen) > b) := by omega
    have h2 : ¬ (limit c.code x seen < i.val+1 ∨ bound ps.length + (5-i.val) > b) := by omega
    simp only [List.length_cons,check,ite_eq_right h1] at ok
    have hi := List.all_eq_true.mp ok i (List.mem_finRange i)
    simp only [ite_eq_right h2] at hi
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    have := ih _ _ _ _ _ (by omega) (by omega) valid.2.1 tf hj
    simpa [Micro.tokens,List.append_assoc] using this

end Seven.ShortMotifs

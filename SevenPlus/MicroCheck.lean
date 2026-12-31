import SevenPlus.Kernel

namespace Seven.Micro
open ShortHoles

abbrev Token := ShortHoles.Word × Nat

def prototypes : List (List Token) := [
  [(⟨0,1,2,3,4,5,6⟩,6),
   (⟨1,2,3,4,0,5,6⟩,6),
   (⟨2,3,4,0,1,5,6⟩,4),
   (⟨5,2,3,4,1,0,6⟩,6),
   (⟨2,3,4,1,5,0,6⟩,6),
   (⟨3,4,1,5,2,0,6⟩,4),
   (⟨0,3,4,1,2,5,6⟩,6),
   (⟨3,4,1,2,0,5,6⟩,6),
   (⟨4,1,2,0,3,5,6⟩,4),
   (⟨5,4,1,2,3,0,6⟩,6),
   (⟨4,1,2,3,5,0,6⟩,6),
   (⟨1,2,3,5,4,0,6⟩,4)],
  [(⟨0,1,2,3,4,5,6⟩,6),
   (⟨1,2,3,4,0,5,6⟩,6),
   (⟨2,3,4,0,1,5,6⟩,6),
   (⟨3,4,0,1,2,5,6⟩,4),
   (⟨5,3,4,0,2,1,6⟩,6),
   (⟨3,4,0,2,5,1,6⟩,6),
   (⟨4,0,2,5,3,1,6⟩,6),
   (⟨0,2,5,3,4,1,6⟩,6),
   (⟨2,5,3,4,0,1,6⟩,2),
   (⟨4,0,1,2,3,5,6⟩,6)],
  [(⟨0,1,2,3,4,5,6⟩,6),
   (⟨1,2,3,4,0,5,6⟩,6),
   (⟨2,3,4,0,1,5,6⟩,6),
   (⟨3,4,0,1,2,5,6⟩,6),
   (⟨4,0,1,2,3,5,6⟩,3),
   (⟨3,5,4,0,2,1,6⟩,6),
   (⟨5,4,0,2,3,1,6⟩,6),
   (⟨4,0,2,3,5,1,6⟩,6),
   (⟨0,2,3,5,4,1,6⟩,6),
   (⟨2,3,5,4,0,1,6⟩,3)],
  [(⟨0,1,2,3,4,5,6⟩,6),
   (⟨1,2,3,4,0,5,6⟩,6),
   (⟨2,3,4,0,1,5,6⟩,6),
   (⟨3,4,0,1,2,5,6⟩,6),
   (⟨4,0,1,2,3,5,6⟩,4),
   (⟨5,4,0,1,3,2,6⟩,6),
   (⟨4,0,1,3,5,2,6⟩,6),
   (⟨0,1,3,5,4,2,6⟩,6),
   (⟨1,3,5,4,0,2,6⟩,6),
   (⟨3,5,4,0,1,2,6⟩,2)]]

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

def tokens : Word → List Step → List Token
  | _, [] => []
  | x, p::ps => (x,p.1.val+1) :: tokens (advance x p) ps

def viable (N : Nat) : Nat → Nat → List Step → Prop
  | _, m, [] => m = 5*N+4
  | l, m, p::ps =>
    (5*N+4)*(l+1) ≤ N*(m+(p.1.val+1)) ∧ viable N (l+1) (m+(p.1.val+1)) ps

def part : Word → List Step → Nat
  | _, [] => 0
  | x,p::ps => if ps.length=3 then x.b%4 else part (advance x p) ps

theorem part_lt (x : Word) (ps : List Step) : part x ps < 4 := by
  induction ps generalizing x with
  | nil => simp [part]
  | cons p ps ih =>
    rw [part]
    split
    · omega
    · apply ih

def check (q N : Nat) : Nat → Nat → Nat → Word → List Word → List Token → Ticket → Bool
  | 0, _, m, x, _, acc, _ =>
    if m ≠ 5*N+4 ∨ x ≠ unit then true else decide (acc.reverse ∈ prototypes)
  | n+1, l, m, x, seen, acc, c =>
    if q < 4 ∧ n = 3 ∧ x.b%4 ≠ q then true else
    let t := limit c.code x seen
    if t = 0 ∨ N*(m+t) < (5*N+4)*(l+1) then true else
    (List.finRange 6).all fun i =>
      let k := i.val+1
      if t < k ∨ N*(m+k) < (5*N+4)*(l+1) then true else
      (List.finRange 5).all fun j =>
        check q N n (l+1) (m+k) (advance x (i,j)) (row i.val x ++ seen) ((x,k)::acc)
          (c.child (((if c.code=0 then 6 else (c.code-1)%6)-k)*5+j.val))

theorem sound (N : Nat) (ps : List Step) (x : Word) (l m : Nat)
    (seen : List Word) (acc : List Token) (c : Ticket)
    (rise : viable N l m ps) (close : after x ps = unit)
    (valid : (trace x ps).Pairwise Apart)
    (fresh : ∀ z ∈ seen, ∀ y ∈ trace x ps, Apart z y)
    (sel : q=4 ∨ ps.length < 4 ∨ part x ps=q)
    (ok : check q N ps.length l m x seen acc c = true) :
    acc.reverse ++ tokens x ps ∈ prototypes := by
  induction ps generalizing x l m seen acc c with
  | nil =>
    change m = 5*N+4 at rise
    change x = unit at close
    simpa [check,rise,close,tokens] using ok
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    simp only [trace, List.pairwise_append] at valid
    have run : ¬ (q < 4 ∧ ps.length=3 ∧ x.b%4 ≠ q) := by
      simp only [List.length_cons,part] at sel
      split at sel <;> omega
    have tail : q=4 ∨ ps.length < 4 ∨ part (advance x (i,j)) ps=q := by
      simp only [List.length_cons,part] at sel
      split at sel <;> omega
    have hl := safe_limit i x seen c.code (fun z hz y hy =>
      fresh z hz y (List.mem_append_left _ hy))
    have tf : ∀ z ∈ row i.val x ++ seen, ∀ y ∈ trace (advance x (i,j)) ps, Apart z y := by
      intro z hz y hy
      rcases List.mem_append.mp hz with h | h
      · exact valid.2.2 z h y hy
      · exact fresh z h y (List.mem_append_right _ hy)
    have a : (5*N+4)*(l+1) ≤ N*(m+(i.val+1)) := rise.1
    have b := Nat.mul_le_mul_left N (show m+(i.val+1) ≤ m+limit c.code x seen by omega)
    have h1 : ¬ (limit c.code x seen = 0 ∨ N*(m+limit c.code x seen) < (5*N+4)*(l+1)) := by omega
    have h2 : ¬ (limit c.code x seen < i.val+1 ∨ N*(m+(i.val+1)) < (5*N+4)*(l+1)) := by omega
    simp only [List.length_cons,check,ite_eq_right run,ite_eq_right h1] at ok
    have hi := List.all_eq_true.mp ok i (List.mem_finRange i)
    simp only [ite_eq_right h2] at hi
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    have := ih _ _ _ _ _ _ rise.2 close valid.2.1 tf tail hj
    simpa [tokens,List.append_assoc] using this

end Seven.Micro

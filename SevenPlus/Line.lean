import SevenPlus.RowSpec
import SevenPlus.Positive

namespace Seven.Prefix
open ClassTree

private theorem endIn (l r : W) (a : Fin 7) (w : W) (eq : l ++ r = w ++ [a])
    (ne : r ≠ []) : a ∈ r := by
  have e := congrArg List.reverse eq
  cases h : r.reverse with
  | nil => simp_all
  | cons v vs =>
    simp [List.reverse_append,h] at e
    have : a ∈ r.reverse := by simp [h,e.1]
    simpa using this

theorem markerClass (u v : V) (h : cls u = cls v) (m : missing u = missing v) : u = v := by
  obtain ⟨x,y,left,right⟩ := (cls_eq_iff_turn u v).mp h
  rw [← m] at right
  have same : u.val ++ [missing u] = v.val ++ [missing u] := by
    rw [left,right]
    by_cases a : x = []
    · simp [a]
    by_cases b : y = []
    · simp [b]
    have hx := endIn y x _ _ right.symm a
    have hy := endIn x y _ _ left.symm b
    have nd : (u.val ++ [missing u]).Nodup := by
      simp [List.nodup_append,u.property.2]
      intro z hz eq; exact missing_spec u (eq ▸ hz)
    rw [left,List.nodup_append] at nd
    exact False.elim (nd.2.2 _ hx _ hy rfl)
  exact Subtype.ext (List.append_cancel_right same)

theorem rotateMarker (v : V) (i : Nat) : missing (rotate v i) = missing v := by
  apply missing_unique
  simp only [rotate,List.rotateLeft,v.property.1,show ¬6 ≤ 1 by decide,↓reduceIte]
  have h := missing_spec v
  have p : (v.val.drop (i%6) ++ v.val.take (i%6)).Perm v.val :=
    List.perm_append_comm.trans (by simp)
  exact fun m => h (p.mem_iff.mp m)

theorem sixLetters (v : V) : ∃ a b c d e f, v.val = [a,b,c,d,e,f] := by
  have h := v.property.1
  generalize v.val = xs at *
  match xs with
  | [a,b,c,d,e,f] => exact ⟨a,b,c,d,e,f,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] |
      _::_::_::_::_::_::_::_ => simp at h <;> omega

theorem rotate_zero (v : V) : rotate v 0 = v := by
  apply Subtype.ext; simp [rotate]

theorem rotate_six (v : V) : rotate v 6 = v := by
  apply Subtype.ext; simp [rotate,List.rotateLeft,v.property.1]

theorem rotateFirst (v : V) (i : Nat) (h : i < 6) :
    (rotate v i).val[0]? = v.val[i]? := by
  simp [rotate,List.rotateLeft,v.property.1,Nat.mod_eq_of_lt h,List.getElem?_append,h]
  omega

theorem rotateInj (v : V) (i j : Nat) (hi : i < 6) (hj : j < 6)
    (eq : cls (rotate v i) = cls (rotate v j)) : i = j := by
  have same := markerClass _ _ eq ((rotateMarker v i).trans (rotateMarker v j).symm)
  have heads := congrArg (fun x : V => x.val[0]?) same
  rw [rotateFirst v i hi,rotateFirst v j hj] at heads
  exact (v.property.2.getElem?_inj (by simpa [v.property.1] using hi)).mp heads

theorem rotateNext (v : V) (i : Nat) (h : i < 6) :
    delta (rotate v i) (rotate v (i+1)) = 1 := by
  have fit : Fits (rotate v i).val (rotate v (i+1)).val 1 := by
    apply (fits_iff _ _ _).mpr
    obtain ⟨a,b,c,d,e,f,eq⟩ := sixLetters v
    have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases casesI with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [rotate,List.rotateLeft,eq]
  have le : delta (rotate v i) (rotate v (i+1)) ≤ 1 := dist_le _ _ _ fit
  have ne : rotate v i ≠ rotate v (i+1) := by
    intro same
    by_cases b : i+1 < 6
    · have := rotateInj v i (i+1) h b (congrArg cls same); omega
    · rw [show i+1=6 by omega,rotate_six,← rotate_zero v] at same
      simp only [rotate_zero] at same
      have t : cls (rotate v i) = cls (rotate v 0) := by rw [rotate_zero,same]
      have := rotateInj v i 0 h (by decide) t
      omega
  have := positive _ _ ne
  omega
end Seven.Prefix

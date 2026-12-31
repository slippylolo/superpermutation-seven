import SevenPlus.IndexLogic
import SevenPlus.Line

namespace Seven.Index
open ShortHoles (Word digits tau)

def vId (v : V) := rank (asWord v)
def representative (k : K) : V :=
  ⟨k.val,k.property.length_eq,k.property.nodup_iff.mpr (by decide)⟩
def cId (k : K) := vId (representative k)

theorem representative_marker (k : K) : missing (representative k) = 6 := by
  apply missing_unique
  change (6 : Fin 7) ∉ k.val
  rw [k.property.mem_iff]
  decide

theorem representative_cls (k : K) : Seven.cls (representative k) = k := by
  apply Subtype.ext
  have n := missing_spec (representative k)
  rw [representative_marker] at n
  rw [cls_val, representative_marker, canonical_split _ [] [] n]
  rfl

private theorem sixList (xs : W) (len : xs.length = 6) :
    ∃ a b c d e f, xs = [a,b,c,d,e,f] := by
  match xs with
  | [a,b,c,d,e,f] => exact ⟨a,b,c,d,e,f,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] |
      _::_::_::_::_::_::_::_ => simp at len <;> omega

theorem turn_word (v : V) : asWord (Prefix.rotate v 1) = tau (asWord v) := by
  obtain ⟨a,b,c,d,e,f,h⟩ := sixList v.val v.property.1
  unfold asWord
  rw [Prefix.rotateMarker]
  simp [Prefix.rotate, List.rotateLeft,h,tau]

theorem reverse_word (v w : V) (h : w.val = v.val.reverse) :
    asWord w = backward (asWord v) := by
  have m := missing_unique w (missing v) (by rw [h,List.mem_reverse]; exact missing_spec v)
  obtain ⟨a,b,c,d,e,f,z⟩ := sixList v.val v.property.1
  simp [asWord,backward,h,z,m]

private theorem center_aux (a b c d e f g : Fin 7)
    (h : (6 : Fin 7) ∈ [a,b,c,d,e,f,g]) :
    (canonical [a,b,c,d,e,f,g] [] ++ [6]).map Fin.val =
      digits (centered ⟨a.val,b.val,c.val,d.val,e.val,f.val,g.val⟩) := by
  have iff6 (x : Fin 7) : (x.val == 6) = decide (x = 6) := by
    by_cases t : x = 6 <;> simp [t] <;> omega
  simp only [centered,iff6]
  by_cases ha : a = 6
  · simp [canonical,ha,digits]
  by_cases hb : b = 6
  · simp [canonical,ha,hb,digits]
  by_cases hc : c = 6
  · simp [canonical,ha,hb,hc,digits]
  by_cases hd : d = 6
  · simp [canonical,ha,hb,hc,hd,digits]
  by_cases he : e = 6
  · simp [canonical,ha,hb,hc,hd,he,digits]
  by_cases hf : f = 6
  · simp [canonical,ha,hb,hc,hd,he,hf,digits]
  have hg : g = 6 := by grind
  simp [canonical,ha,hb,hc,hd,he,hf,hg,digits]

theorem center_word (v : V) :
    asWord (representative (Seven.cls v)) = centered (asWord v) := by
  apply digitsInj
  rw [asWord_digits, completed, representative_marker]
  change ((Seven.cls v).val ++ [6]).map Fin.val = _
  rw [cls_val]
  have hm : (6 : Fin 7) ∈ v.val ++ [missing v] := by
    by_cases m : (6 : Fin 7) ∈ v.val
    · simp [m]
    · simp [missing_unique v _ m]
  obtain ⟨a,b,c,d,e,f,h⟩ := sixList v.val v.property.1
  rw [h] at hm
  simpa [asWord,h] using center_aux a b c d e f (missing v) hm

theorem vId_zero (v : V) (h : completed v = [0,1,2,3,4,5,6]) : vId v = 0 := by
  have e : asWord v = ShortHoles.unit := digitsInj (by rw [asWord_digits,h]; rfl)
  rw [vId,e]; decide

private theorem exhaust {α : Type} (xs ys : List α) (n : xs.Nodup)
    (sub : xs ⊆ ys) (s : xs.length = ys.length) : ys ⊆ xs := by
  intro a ha
  apply Classical.byContradiction
  intro h
  have nd := List.nodup_cons.mpr ⟨h,n⟩
  have t : a :: xs ⊆ ys := by grind
  have := nd.length_le_of_subset t
  simp [s] at this
  omega

private theorem every (v : V) : asWord v ∈ catalogue.marks.map (fun e => asWord e.1) := by
  have n : (completed v).Nodup := by
    simp [completed,List.nodup_append,v.property.2]
    grind [missing_spec]
  obtain ⟨e,he,h,_⟩ := marked _ (by simp [completed,v.property.1]) n
  have t : e.1 = v := Subtype.ext (by simpa [completed,v.property.1] using h.symm)
  exact List.mem_map.mpr ⟨e,he,congrArg _ t⟩

theorem everyIndexed (check : ∀ i, i < 5040 → Spec i) (v : V) :
    ∃ i < 5040, word i = asWord v := by
  let xs := (List.range 5040).map word
  let ys := catalogue.marks.map (fun e => asWord e.1)
  have nd : xs.Nodup := by
    unfold xs
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_range)
    intro i j hi hj ne eq
    have a := (check i (List.mem_range.mp hi)).id
    have b := (check j (List.mem_range.mp hj)).id
    exact ne (a.symm.trans ((congrArg rank eq).trans b))
  have sub : xs ⊆ ys := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    obtain ⟨u,e⟩ := indexedValid _ (check _ (List.mem_range.mp hi))
    rw [←e]
    exact every u
  have size : xs.length = ys.length := by
    simp only [xs,ys,List.length_map,List.length_range,catalogue.count]
  obtain ⟨i,hi,e⟩ := List.mem_map.mp (exhaust xs ys nd sub size (every v))
  exact ⟨i,List.mem_range.mp hi,e⟩
end Seven.Index

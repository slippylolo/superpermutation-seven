import PeakProof
import PeakChecked
import SevenPlus.NormalIntervals
namespace Seven.SoloPeak
open Lead Prefix Dense Cuts.Early.Interval

theorem normal (v : Valid t) (up : Ends.Rising t) (hli : 23 ≤ t.length) (hhi : t.length ≤ 25)
    (peak : 29 ≤ Ends.D t) (norm : ∀ x xs, t=x::xs → Index.vId x.1=0) :
    ids t ∈ patterns t.length := by
  have ok := List.all_eq_true.mp census t.length (by simp;omega)
  have vh := Rename.plain_valid Dense.encoding Rename.faithful _ v
  change Fast.valid plain (ids t) at vh
  have climb := climbs_rows t 0 (by simpa [Ends.Rising] using up) (by omega)
  have tall : 29 ≤ height (ids t) := by rw [height_rows];exact peak
  cases t with
  | nil => simp at hli
  | cons x xs =>
    have eq : ids (x::xs) = (0,x.2)::ids xs := by
      change (Index.vId x.1,x.2)::ids xs = _
      rw [norm _ _ rfl]
    rw [eq] at vh climb tall ⊢
    unfold check at ok
    have count : (x::xs).length = (ids xs).length+1 := by simp [ids]
    rw [count] at ok ⊢
    exact SoloPeak.valid_walk _ [] (0,x.2) _ ok vh climb (by simpa [Lead.mark] using tall) (by simp [Lead.mark])

theorem placed (v : Valid t) (up : Ends.Rising t) (hli : 23 ≤ t.length) (hhi : t.length ≤ 25)
    (peak : 29 ≤ Ends.D t) : ∃ p, ids (permute p t) ∈ patterns t.length := by
  cases t with
  | nil => simp at hli
  | cons x xs =>
    let P := Rename.normalize x.1
    have start : ∀ y ys, permute P (x::xs) = y::ys → Index.vId y.1 = 0 := by
      intro y ys h
      rw [←(List.cons.inj h).1]
      exact Index.vId_zero _ (Rename.normalized x.1)
    have rise : Ends.Rising (permute P (x::xs)) := by
      intro a b split ne
      have eq := congrArg (List.map (Rename.row P.symm)) split
      have old : x::xs = permute P.symm a ++ permute P.symm b := by
        simpa only [permute,Rename.rows_left,List.map_append] using eq
      simpa only [driftRename] using up _ _ old (by simpa [permute] using ne)
    have v' : Valid (permute P (x::xs)) := Rename.valid_map P _ v
    have g := normal v' rise (by simpa [permute] using hli) (by simpa [permute] using hhi)
      (by rw [driftRename];exact peak) start
    exact ⟨P,by simpa only [permute,List.length_map] using g⟩

theorem not25 (v : Valid t) (up : Ends.Rising t) (peak : 29 ≤ Ends.D t) : t.length ≠ 25 := by
  intro eq
  obtain ⟨_,g⟩ := placed v up (by omega) (by omega) peak
  simp [patterns,eq] at g
end Seven.SoloPeak

import SevenPlus.IntervalMove
import SevenPlus.IndexBridge
namespace Seven.Cuts.Early.Interval
open Prefix

@[simp] theorem driftRename (P : Rename.Perm) (w : List Row) :
    Ends.D (permute P w) = Ends.D w := by simp [Ends.D,permute]

theorem backRename (P : Rename.Perm) (w : List Row) :
    Dense.back (permute P w) = permute P (Dense.back w) := by
  have rev (v : V) : Dense.rev (Rename.state P v) = Rename.state P (Dense.rev v) := by
    apply Subtype.ext
    simp [Dense.rev,Rename.state]
  have row (r : Row) : Dense.revRow (Rename.row P r) = Rename.row P (Dense.revRow r) := by
    simp [Dense.revRow,Rename.row,last,←Rename.rotate_map,rev]
  induction w with
  | nil => rfl
  | cons r rs ih => simpa [permute,row] using congrArg (fun l => l++[Rename.row P (Dense.revRow r)]) ih

private theorem undo (P : Rename.Perm) (e : permute P w = a++b) :
    w = permute P.symm a ++ permute P.symm b := by
  have := congrArg (List.map (Rename.row P.symm)) e
  simpa only [permute,Rename.rows_left,List.map_append] using this

private theorem rise (P : Rename.Perm) (up : Ends.Rising w) : Ends.Rising (permute P w) := by
  intro a b e ne
  have := up _ _ (undo P e) (by simpa [permute] using ne)
  simpa only [driftRename] using this

theorem Case.rename (P : Rename.Perm) (c : Case k z l f b t) :
    Case k (permute P z) (permute P l) (permute P f) (permute P b) (permute P t) := by
  refine ⟨Rename.valid_map P z c.valid,?_,by simpa [permute] using c.longer,
    by simpa [permute] using c.lo,by simpa [permute] using c.hi,?_⟩
  · refine ⟨by simp [permute,c.cuts.left],by simp [permute,c.cuts.right],?_,?_,?_,rise P c.cuts.last⟩
    · rw [backRename]; exact rise P c.cuts.first
    · intro a b e; simpa only [driftRename] using c.cuts.after _ _ (undo P e)
    · intro a b e; simpa only [driftRename] using c.cuts.before _ _ (undo P e)
  · simpa [permute,Ends.D] using c.mode

theorem longOfNormal (pass : NormalLongTests) : LongTests := by
  intro k z l f b t c long
  have len := long.1
  cases t with
  | nil => simp at len
  | cons x xs =>
    let P := Rename.normalize x.1
    have start : ∀ y ys, permute P (x::xs) = y::ys → Index.vId y.1 = 0 := by
      intro y ys e
      have eq := (List.cons.inj e).1
      rw [←eq]
      exact Index.vId_zero _ (Rename.normalized x.1)
    obtain ⟨a,e,split,ok⟩ := pass _ _ _ _ _ _ (c.rename P) (by simpa [permute] using len) start
    refine ⟨permute P.symm a,permute P.symm e,undo P split,armsRename P ?_⟩
    simpa [permute,List.map_map,Function.comp_def] using ok
end Seven.Cuts.Early.Interval

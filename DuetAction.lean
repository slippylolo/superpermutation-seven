import DuetFlip
import CrossRows
import SevenPlus.WholeLink
namespace Seven.PositiveBridge
open ClassTree Prefix
abbrev perm (x : V) := (Rename.normalize x).symm

def onRows (x : V) (r : Bool) (m : List Row) :=
  let a := m.map (Rename.row (perm x))
  if r then Dense.back a else a

def onCycle (x : V) (r : Bool) (j : List V) :=
  let a := j.map (Rename.state (perm x))
  if r then Reflection.flip a else a

def stateId (x i : Nat) :=
  Index.rank (ShortHoles.relabel (MovePrice.digit (Index.word x)) (Index.word i))

def onIds (x : Nat) (r : Bool) (ids : Walk.Path) :=
  let a := ids.map fun v => (stateId x v.1,v.2)
  if r then a.reverse.map (fun v => (Index.reverse (Lead.cell v).last,v.2)) else a

theorem stateId_eq (x v : V) :
    stateId (Index.vId x) (Index.vId v) = Index.vId (Rename.state (perm x) v) := by
  rw [stateId,Index.word_eq,Index.word_eq,←MovePrice.renamed_word];rfl

private theorem backIds (h : Dense.Sizes a) :
    Lead.ids (Dense.back a) =
      (Lead.ids a).reverse.map (fun v => (Index.reverse (Lead.cell v).last,v.2)) := by
  unfold Lead.ids Dense.back
  rw [List.map_map,←List.map_reverse,List.map_map]
  apply List.map_congr_left
  intro r m
  have e := (Dense.rowInfoF 0 0 (fun _ => 1) r (h r (by simpa using m))).2.2.1
  change (Lead.cell (Dense.liftRow r)).last = Index.vId (last r) at e
  change (_,_) = (Index.reverse (Lead.cell (Dense.liftRow r)).last,_)
  rw [e,Index.reverse_eq (last r) (Dense.rev (last r)) rfl]
  rfl

theorem idsAction (x : V) (r : Bool) (v : Dense.Valid a) :
    onIds (Index.vId x) r (Lead.ids a) = Lead.ids (onRows x r a) := by
  have eq : (Lead.ids a).map (fun u => (stateId (Index.vId x) u.1,u.2)) =
      Lead.ids (a.map (Rename.row (perm x))) := by
    simp [Lead.ids,List.map_map,Function.comp_def,Dense.liftRow,Dense.Encoding.lift,
      Dense.encoding,Rename.row,stateId_eq]
  unfold onIds onRows
  rw [eq]
  cases r
  · rfl
  · exact (backIds (Rename.valid_map _ _ v).sizes).symm

theorem Duet.undoAction (x : V) (r : Bool) (v : Dense.Valid a)
    (h : Duet (onCycle x r j) (onRows x r a) p U A) :
    ∃ p', Duet j a p' U A := by
  cases r
  · exact ⟨_,h.pull (perm x)⟩
  · exact ⟨_,(h.flipBack (Rename.valid_map _ _ v).sizes).pull (perm x)⟩

theorem onRows_valid (x : V) (r : Bool) (v : Dense.Valid a) :
    Dense.Valid (onRows x r a) := by
  cases r
  · exact Rename.valid_map _ _ v
  · exact (Rename.valid_map _ _ v).mirror

theorem onCycle_cost (x : V) (r : Bool) (j : List V) :
    cycleCost (onCycle x r j) = cycleCost j := by cases r <;> simp [onCycle]

theorem onCycle_fix (x : V) (r : Bool) (fixed : trial.fixed j)
    (keep : WholeGate.image trial.mask (Index.vId x) r = trial.mask) :
    trial.fixed (onCycle x r j) := by
  intro i
  have e := WholeGate.carried trial.mask j fixed x r i
  rw [keep] at e
  cases r
  · exact e
  · simpa [onCycle,perm,Reflection.flip,hits,MovePrice.trans,List.map_map,Function.comp_def] using e

end Seven.PositiveBridge

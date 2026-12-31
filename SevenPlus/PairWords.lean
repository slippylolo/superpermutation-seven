import SevenPlus.PairPlacement
import SevenPlus.BridgeParts
import SevenPlus.Indexed
import SevenPlus.RenameDense
import SevenPlus.RenameWord

namespace Seven.Pairs
open ShortHoles Prefix Dense ClassTree

def raw (w : List Row) := w.map Micro.token

@[simp] theorem raw_append (u v : List Row) : raw (u++v) = raw u ++ raw v := List.map_append
@[simp] theorem raw_nil : raw [] = [] := rfl
@[simp] theorem raw_cons (r : Row) (w : List Row) : raw (r::w) = Micro.token r :: raw w := rfl

theorem index_id (v : V) : cid (asWord v) = Index.cId (cls v) := by
  change Index.rank (Index.centered (asWord v)) = Index.rank (asWord (Index.representative (cls v)))
  rw [Index.center_word]

private theorem rotate_word (x : V) (k : Nat) (h : k < 6) :
    asWord (rotate x k) = iter tau k (asWord x) := by
  obtain ⟨a,b,c,d,e,f,eq⟩ := sixLetters x
  unfold asWord
  rw [rotateMarker]
  have casesK : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases casesK with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rotate,List.rotateLeft,eq,tau,iter]

private theorem row_snoc (n : Nat) (x : Word) :
    row (n+1) x = row n x ++ [iter tau (n+1) x] := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact congrArg (x::·) (ih (tau x))

private theorem row_word (x : V) (k : Nat) (h : k < 6) :
    (visits (x,k+1)).map asWord = row k (asWord x) := by
  induction k with
  | zero => simp [visits,rotate_zero,row]
  | succ k ih =>
    have eq : visits (x,k+1+1) = visits (x,k+1) ++ [rotate x (k+1)] := by
      simp [visits,List.range_succ]
    rw [eq,List.map_append,ih (by omega),row_snoc]
    simp [rotate_word x (k+1) h]

theorem end_word (r : Row) (sz : sized r) :
    endpoint (Micro.token r) = asWord (last r) := by
  exact (rotate_word r.1 (r.2-1) (by unfold sized at sz;omega)).symm

theorem raw_hits (sz : Sizes w) : hits (raw w) = (states w).map asWord := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    have a := sz r (by simp)
    unfold sized at a
    have e := row_word r.1 (r.2-1) (by omega)
    rw [show r.2-1+1=r.2 by omega] at e
    change row (r.2-1) (asWord r.1) ++ hits (raw w) = _
    rw [←e,ih (fun t h => sz t (by simp [h])),states_cons,List.map_append]

theorem raw_drift (w : List Row) : drift (raw w) = Ends.D w := by
  induction w with
  | nil => rfl
  | cons r rs ih =>
    rw [raw_cons,drift_cons,ih,Ends.D_cons]
    rfl

theorem raw_simple (v : Valid w) : ((hits (raw w)).map cid).Nodup := by
  rw [raw_hits v.sizes,List.map_map]
  change ((states w).map (fun x => cid (asWord x))).Pairwise (· ≠ ·)
  simp only [List.pairwise_map,index_id]
  have h := v.simple
  change ((states w).map cls).Pairwise (· ≠ ·) at h
  rw [List.pairwise_map] at h
  exact List.Pairwise.imp (fun ne eq => ne (Index.cId_inj eq)) h

theorem raw_apart (u v : List Row) (hs : Sizes u) (ht : Sizes v) (h : Ends.differentParts u v) :
    apart (hits (raw u)) (hits (raw v)) := by
  rw [raw_hits hs,raw_hits ht]
  unfold apart
  rw [List.map_map,List.map_map]
  intro i hi j hj eq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  change cid (asWord x) = cid (asWord y) at eq
  rw [index_id,index_id] at eq
  exact h x hx y hy (Index.cId_inj eq)

theorem reverse_word (v : V) : asWord (rev v) = backward (asWord v) := by
  obtain ⟨a,b,c,d,e,f,eq⟩ := sixLetters v
  unfold asWord
  rw [rev_missing]
  simp [rev,eq,backward]

theorem raw_back (sz : Sizes rs) : raw (back rs) = mirror (raw rs) := by
  unfold raw back mirror
  rw [List.map_map,←List.map_reverse,List.map_map]
  apply List.map_congr_left
  intro r hr
  have a := sz r (by simpa using hr)
  change (asWord (rev (last r)),r.2) = (backward (endpoint (Micro.token r)),r.2)
  rw [end_word r a,reverse_word]

end Seven.Pairs

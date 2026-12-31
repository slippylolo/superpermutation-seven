import CycleRules
import SevenPlus.Tagged
import SevenPlus.RenameDense

namespace Seven.PositiveBridge
open Prefix ClassTree Dense

def claim (r : Fast.Row) : Nat :=
  (Fast.reference Index.cls (fun _=>1) r.1 (if r.2=5 then 6 else r.2)).mask

def touch (w v : Nat) : Bool := (Index.word w).b == (Index.word v).e

theorem claim_bits (h : sized r) (i : Nat) :
    (claim (liftRow r)).testBit i = true ↔ ∃ c, hits cls (claims r) c ∧ Index.cId c = i := by
  let a := (r.1,if r.2=5 then 6 else r.2)
  have sz : sized a := by unfold sized a;split <;> simp_all [sized]
  have t := (rowInfoF 0 0 (fun _=>1) a sz).1 i
  change (claim (liftRow r)).testBit i = true ↔ i ∈ (claims r).map (Index.cId ∘ cls) at t
  rw [t,←List.map_map,List.mem_map]
  rfl

theorem apart_claim (hr : sized r) (ht : sized t) (ok : apart r t) :
    claim (liftRow r) &&& claim (liftRow t) = 0 := by
  apply Fast.noMeet
  intro i a b
  obtain ⟨x,hx,ex⟩ := (claim_bits hr i).mp a
  obtain ⟨y,hy,ey⟩ := (claim_bits ht i).mp b
  have same := Index.cId_inj (ex.trans ey.symm)
  exact ok _ (same ▸ hx) hy

theorem legal_touch (ok : legal r t) (d : seam r t = 2) (full : r.2=6 ∨ t.2=6) :
    touch (Index.vId (last r)) (Index.vId t.1) = true := by
  let x := last r
  let y := t.1
  have fit := (fits_iff x y (delta x y)).mp (search_ok _ _ _)
  change delta x y = 2 at d
  unfold legal seam at ok
  change (_ ∨ _) ∧ (r.2=6 → y.val.getD (6-delta x y) 0 ∈ x.val.drop 1) ∧
    (t.2=6 → x.val.getD (delta x y-1) 0 ∈ y.val.take 5) at ok
  obtain ⟨a,b,c,f,g,h,u⟩ := sixLetters x
  obtain ⟨k,l,m,n,p,q,v⟩ := sixLetters y
  have sx := x.property.2
  have sy := y.property.2
  change touch (Index.vId x) (Index.vId y) = true
  simp [touch,Index.word_eq,asWord,u,v]
  simp [d,u,v] at fit ok sx sy
  grind

theorem apart_rename (P : Rename.Perm) (h : apart r t) :
    apart (Rename.row P r) (Rename.row P t) := by
  have eq (r : Row) : claims (Rename.row P r) = (claims r).map (Rename.state P) :=
    Rename.visits_map P (r.1,if r.2=5 then 6 else r.2)
  intro c a b
  rw [eq] at a b
  exact h _ (Rename.hits_map P _ _ a) (Rename.hits_map P _ _ b)

theorem touch_rename (P : Rename.Perm) (h : touch (Index.vId x) (Index.vId y)) :
    touch (Index.vId (Rename.state P x)) (Index.vId (Rename.state P y)) = true := by
  simp only [touch,Index.word_eq,beq_iff_eq] at h ⊢
  simp [Rename.asWord_map,ShortHoles.relabel,h]

end Seven.PositiveBridge

import ARise
namespace Seven.ALane
open Turbo ARoute

theorem checked_slot (hc : checked=true) (i : Address) : valid i=true := by
  let j : Fin 5040 := ⟨i.val.toNat,i.property⟩
  have h : addr j = i := by
    apply Subtype.ext
    apply USize.toNat_inj.mp
    rfl
  rw [←h]
  exact List.all_eq_true.mp hc j (by simp)

theorem distinct (hc : checked=true) (st : Stable t) (i : Address) :
    (ACells.ids (slot t i).cls).Nodup := by
  rw [(st i).1]
  have h := checked_slot hc i
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem step_ok (hc : checked=true) (i : Address) (m : Hint) (k : Nat) (lo : 1≤k) (hi : k≤6) :
    ARoute.transfer i m k=true := by
  have h := checked_slot hc i
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  apply h.2 m (by cases m <;> simp) k
  simp
  omega

def holds (u : Board) (xs : List Tile.Id) := ∀ i∈xs,u[i.val]=true

theorem bound_le (a : holds u xs) (g : Tile.Tags) : allowed u g ≤ bound xs g := by
  have h (i : Tile.Id) (m : i∈xs) : u[i.val]=true := a i m
  unfold allowed bound; grind

theorem keep (a : holds u xs) (g : Tile.Tags) (hk : k≤6) :
    holds (change u g k true) (slots g k ++ xs) := by
  intro i hit
  rw [ACells.flag,ACells.enlist _ hk,ACells.filled]
  by_cases h : i∈ACells.slots g k
  · rw [ite_eq_left h];decide
  rw [ite_eq_right h,←ACells.flag]
  exact a i ((List.mem_append.mp hit).resolve_left h)

def permission (t : Book) (u : Board) (o : Op) :=
  o.width≤6 ∧ min o.full (allowed u (slot t o.idx).cls) ≤ o.width ∧ holds u (need o.idx o.mark)
def admitted (t : Book) (u : Board) (v : Nav) (r : Phase) :=
  proper v=true ∧ ∀ o∈recipe v r,permission t u o

theorem ready_op (st : Stable t) (a : holds u xs) (ok : ARoute.fits xs o=true) : permission t u o := by
  simp only [ARoute.fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at ok
  have h := bound_le a (atSlot o.idx).cls
  refine ⟨ok.1.1,?_,fun i hi=>a i (ok.2 i hi)⟩
  rw [(st o.idx).1]
  omega

theorem next_eq (h : p.pick=q.pick) : next p k=next q k := by simp only [next,h]

theorem pass (hc : checked=true) (st : Stable t) (hu : holds u (need i m)) (lo : 1≤k) (hi : k≤6) :
    admitted t (change u (slot t i).cls k true) (next (slot t i) k) (after m k) := by
  obtain ⟨cl,ve⟩ := st i
  rw [cl,next_eq ve]
  have h := step_ok hc i m k lo hi
  simp only [ARoute.transfer,Bool.and_eq_true,List.all_eq_true] at h
  exact ⟨h.1,fun o ho=>ready_op st (keep hu _ hi) (h.2 o ho)⟩

end Seven.ALane

import SevenPlus.EndContext
import SevenPlus.RenameDense

namespace Seven.EndNames
open Prefix ClassTree Reflection
theorem permutation (f : Naming) (inj : Function.Injective f) (small : ∀ i, f i < 7) :
    ∃ P : Rename.Perm, ∀ i, (P.toFun i).val = f i := by
  let F (i : Fin 7) : Fin 7 := ⟨f i,small i⟩
  have fi : Function.Injective F := fun _ _ e => inj (congrArg Fin.val e)
  have surj (i : Fin 7) : ∃ j, F j = i := by
    let xs : List (Fin 7) := [0,1,2,3,4,5,6]
    have all : ∀ y, y ∈ xs := by decide
    have nd : (xs.map F).Nodup := List.pairwise_map.mpr
      (List.Pairwise.imp (fun ne eq => ne (fi eq)) (show xs.Nodup by decide))
    have mem : i ∈ xs.map F := by
      apply Classical.byContradiction
      intro h
      have bound := (List.nodup_cons.mpr ⟨h,nd⟩).length_le_of_subset (l₂ := xs)
        (fun x _ => all x)
      simp at bound
      omega
    obtain ⟨j,_,eq⟩ := List.mem_map.mp mem
    exact ⟨j,eq⟩
  let g := fun i => Classical.choose (surj i)
  have right : ∀ i, F (g i) = i := fun i => Classical.choose_spec (surj i)
  exact ⟨⟨F,g,fun i => fi (right (F i)),right⟩,fun _ => rfl⟩

def names (a : List Row) := a.map (token Fin.val)
def move (P : Rename.Perm) (a : List Row) := a.map (Rename.row P)
@[simp] theorem move_append (P : Rename.Perm) (a b : List Row) :
    move P (a++b) = move P a ++ move P b := by simp [move]
@[simp] theorem move_states (P : Rename.Perm) (a : List Row) :
    states (move P a) = (states a).map (Rename.state P) := Rename.states_map ..

theorem names_move (P : Rename.Perm) (f : Naming) (e : ∀ i, (P.toFun i).val = f i)
    (a : List Row) : names (move P a) = a.map (token f) := by
  unfold names move
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  change ((completed (Rename.state P r.1)).map Fin.val,r.2) = ((completed r.1).map f,r.2)
  simp [List.map_map,Function.comp_def,e]

private theorem mapped_get (P : Rename.Perm) (v : V) (i : Nat) (h : i<6) :
    (Rename.state P v).val.getD i 0 = P.toFun (v.val.getD i 0) := by
  simp [Rename.state,List.getD_eq_getElem?_getD,v.property.1,h]

theorem legal_move (P : Rename.Perm) (r t : Row) (h : legal r t) :
    legal (Rename.row P r) (Rename.row P t) := by
  unfold legal at h ⊢
  rw [Rename.seam_map]
  have e : last (Rename.row P r) = Rename.state P (last r) := (Rename.rotate_map ..).symm
  rw [e]
  obtain ⟨d,ex,en⟩ := h
  refine ⟨d,?_,?_⟩
  · intro full
    change (Rename.state P t.1).val.getD _ 0 ∈ ((last r).val.map P.toFun).drop 1
    rw [mapped_get _ _ _ (by omega),← List.map_drop]
    exact List.mem_map.mpr ⟨_,ex full,rfl⟩
  · intro full
    change (Rename.state P (last r)).val.getD _ 0 ∈ (t.1.val.map P.toFun).take 5
    rw [mapped_get _ _ _ (by omega),← List.map_take]
    exact List.mem_map.mpr ⟨_,en full,rfl⟩

theorem lawful_move (P : Rename.Perm) (rs : List Row) (h : lawful rs) : lawful (move P rs) := by
  induction rs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => exact h
    | cons y ys => exact ⟨h.1,legal_move P _ _ h.2.1,ih h.2.2⟩

theorem claims_move (P : Rename.Perm) (r : Row) :
    claims (Rename.row P r) = (claims r).map (Rename.state P) :=
  Rename.visits_map P (r.1,if r.2=5 then 6 else r.2)

theorem apart_move (P : Rename.Perm) (rs : List Row) (h : rs.Pairwise apart) :
    (move P rs).Pairwise apart := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ h
  intro x y ne c a b
  rw [claims_move] at a b
  exact ne _ (Rename.hits_map _ _ _ a) (Rename.hits_map _ _ _ b)

@[simp] theorem units_move (P : Rename.Perm) (rs : List Row) : units (move P rs) = units rs := by
  have eq : heavies (rs.map (Rename.row P)) = heavies rs := by
    induction rs with
    | nil => rfl
    | cons x xs ih => cases xs <;> simp_all [heavies]
  simp [units,move,eq]

@[simp] theorem score_move (P : Rename.Perm) (rs : List Row) : score (move P rs) = score rs := by
  simp [score]

@[simp] theorem fives_move (P : Rename.Perm) (rs : List Row) : fives (move P rs) = fives rs := by
  simp [move,fives,List.filter_map,Function.comp_def,Rename.row]

@[simp] theorem cost_move (P : Rename.Perm) (r a : List Row) :
    backCost (move P r) (move P a) = backCost r a := by
  have x := unitsAdd r a
  have y := unitsAdd (move P r) (move P a)
  rw [←move_append,units_move,units_move] at y
  unfold backCost
  omega

theorem heavy_move (P : Rename.Perm) (h : Heavy r a) : Heavy (move P r) (move P a) := by
  obtain ⟨l,s,t,ts,rfl,rfl,hs⟩ := h
  exact ⟨move P l,Rename.row P s,Rename.row P t,move P ts,by simp [move],rfl,by simpa⟩

end Seven.EndNames
